/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie022
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch94916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch91331 tailBranch94915

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31139094279) (Tr.node (17179869184, 30187550351) (Tr.node
    (17179869184, 29606756668) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503945153) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951725582) (Tr.node (17179869184,
    29475489287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548564230) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184,
    29737302319) (Tr.node (17179869184, 29456405319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524292879) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30053189811) (Tr.node (17179869184, 29498786571) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559632144) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch94930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch91345 tailBranch94929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31137456171) (Tr.node (17179869184, 30186979347) (Tr.node
    (17179869184, 29606745712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503938199) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29951212138) (Tr.node (17179869184,
    29475446185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548508513) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184,
    29736670197) (Tr.node (17179869184, 29456400270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524291451) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052643532) (Tr.node (17179869184, 29498746127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559552328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch94944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch91359 tailBranch94943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94957 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31135820364) (Tr.node (17179869184, 30186557010) (Tr.node
    (17179869184, 29606726820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503931247) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950771535) (Tr.node (17179869184,
    29475397328) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548463088) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184,
    29736101439) (Tr.node (17179869184, 29456393363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524290022) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30052198213) (Tr.node (17179869184, 29498699388) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559487109) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch94958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch91373 tailBranch94957

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94971 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31134186854) (Tr.node (17179869184, 30186134916) (Tr.node
    (17179869184, 29606707933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503924296) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29950331092) (Tr.node (17179869184,
    29475348478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548417672) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184,
    29735532855) (Tr.node (17179869184, 29456386457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524288594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051753093) (Tr.node (17179869184, 29498652656) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559421905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch94972 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch91387 tailBranch94971

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133418427) (Tr.node (17179869184, 30185713065) (Tr.node
    (17179869184, 29606696981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503914198) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949957825) (Tr.node (17179869184,
    29475293516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548381492) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184,
    29734901353) (Tr.node (17179869184, 29456381410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524285295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30051207637) (Tr.node (17179869184, 29498605932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559342153) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch94986 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch91401 tailBranch94985

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch94999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31133191629) (Tr.node (17179869184, 30185143650) (Tr.node
    (17179869184, 29606678106) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503900367) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949646138) (Tr.node (17179869184,
    29475238562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548336098) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184,
    29734203672) (Tr.node (17179869184, 29456374506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050662423) (Tr.node (17179869184, 29498552463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559246395) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch95000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch91415 tailBranch94999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31132426328) (Tr.node (17179869184, 30184722205) (Tr.node
    (17179869184, 29606667159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503890271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949334564) (Tr.node (17179869184,
    29475183616) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548280449) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184,
    29733506204) (Tr.node (17179869184, 29456367603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30050217811) (Tr.node (17179869184, 29498505753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559166676) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch95014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch91429 tailBranch95013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95027 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131662095) (Tr.node (17179869184, 30184301002) (Tr.node
    (17179869184, 29606656214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503880177) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29949023102) (Tr.node (17179869184,
    29475128678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548224812) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184,
    29732808948) (Tr.node (17179869184, 29456360700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524283210) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049773396) (Tr.node (17179869184, 29498459049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29559086976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch95028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch91443 tailBranch95027

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch95029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch95028 tailBranch93236

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131435188) (Tr.node (17179869184, 30183732751) (Tr.node
    (17179869184, 29606645272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503866355) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948650445) (Tr.node (17179869184,
    29475079861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548179442) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184,
    29732042347) (Tr.node (17179869184, 29456351651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524282881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30049229002) (Tr.node (17179869184, 29498418643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558991293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch95042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch91457 tailBranch95041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch95043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch95042 tailBranch93250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131428852) (Tr.node (17179869184, 30182995681) (Tr.node
    (17179869184, 29606626425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503848222) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29948211158) (Tr.node (17179869184,
    29475024939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548143289) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184,
    29731345497) (Tr.node (17179869184, 29456344751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524281455) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048684848) (Tr.node (17179869184, 29498378244) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558895632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch95056 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch91471 tailBranch95055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch95057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch95056 tailBranch93264

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95069 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31131203099) (Tr.node (17179869184, 30182068099) (Tr.node
    (17179869184, 29606615487) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503834404) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947699819) (Tr.node (17179869184,
    29474963557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548107143) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184,
    29730579385) (Tr.node (17179869184, 29456337851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524278163) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30048240941) (Tr.node (17179869184, 29498331565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558815980) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch95070 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch91485 tailBranch95069

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch95071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch95070 tailBranch93278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130977659) (Tr.node (17179869184, 30181141049) (Tr.node
    (17179869184, 29606604552) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503820588) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29947188664) (Tr.node (17179869184,
    29474902184) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548071005) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184,
    29729813506) (Tr.node (17179869184, 29456330952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524274872) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047797230) (Tr.node (17179869184, 29498284893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558736347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch95084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch91499 tailBranch95083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch95085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch95084 tailBranch93292

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95097 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130971174) (Tr.node (17179869184, 30180405040) (Tr.node
    (17179869184, 29606585724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503806775) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29946600102) (Tr.node (17179869184,
    29474847285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548043029) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184,
    29728975175) (Tr.node (17179869184, 29456321909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524271581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30047253893) (Tr.node (17179869184, 29498231492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558671244) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch95098 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch91513 tailBranch95097

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch95099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch95098 tailBranch93306

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95111 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130964698) (Tr.node (17179869184, 30179669453) (Tr.node
    (17179869184, 29606556877) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503796688) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945928740) (Tr.node (17179869184,
    29474798498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29548006907) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184,
    29728209741) (Tr.node (17179869184, 29456310433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524265657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30046600950) (Tr.node (17179869184, 29498178099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558619203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch95112 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch91527 tailBranch95111

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch95113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch95112 tailBranch93320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130867420) (Tr.node (17179869184, 30178744224) (Tr.node
    (17179869184, 29606538057) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503789742) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29945340574) (Tr.node (17179869184,
    29474749718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547961606) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184,
    29727444541) (Tr.node (17179869184, 29456296235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524256333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045948297) (Tr.node (17179869184, 29498117530) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558578759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch95126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch91541 tailBranch95125

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch95127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch95126 tailBranch93334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130770276) (Tr.node (17179869184, 30177819525) (Tr.node
    (17179869184, 29606519242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503782796) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944752620) (Tr.node (17179869184,
    29474700945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547916313) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184,
    29726679574) (Tr.node (17179869184, 29456282038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524247011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30045295932) (Tr.node (17179869184, 29498056970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558538325) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch95140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch91555 tailBranch95139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch95141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch95140 tailBranch93348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130673266) (Tr.node (17179869184, 30176683962) (Tr.node
    (17179869184, 29606490424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503778406) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29944242252) (Tr.node (17179869184,
    29474646081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547860811) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184,
    29725914839) (Tr.node (17179869184, 29456267844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524241089) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044753417) (Tr.node (17179869184, 29497988785) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558508018) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch95154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch91569 tailBranch95153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch95155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch95154 tailBranch93362

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95167 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130576390) (Tr.node (17179869184, 30175549048) (Tr.node
    (17179869184, 29606461614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503775987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943654750) (Tr.node (17179869184,
    29474597321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547794068) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184,
    29725219520) (Tr.node (17179869184, 29456250641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524231771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30044101680) (Tr.node (17179869184, 29497920611) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558467604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch95168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch91583 tailBranch95167

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch95169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch95168 tailBranch93376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95181 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130570299) (Tr.node (17179869184, 30174625704) (Tr.node
    (17179869184, 29606442809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503771599) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29943067461) (Tr.node (17179869184,
    29474542473) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547738587) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184,
    29724455272) (Tr.node (17179869184, 29456236451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524225851) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30043330820) (Tr.node (17179869184, 29497844365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558427200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch95182 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch91597 tailBranch95181

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch95183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch95182 tailBranch93390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130564217) (Tr.node (17179869184, 30173702887) (Tr.node
    (17179869184, 29606424009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503767212) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29942480383) (Tr.node (17179869184,
    29474487634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547683117) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184,
    29723691257) (Tr.node (17179869184, 29456222262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524219933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30042560300) (Tr.node (17179869184, 29497768132) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558386805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch95196 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch91611 tailBranch95195

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch95197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch95196 tailBranch93404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130558143) (Tr.node (17179869184, 30172570167) (Tr.node
    (17179869184, 29606395227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503764793) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941810928) (Tr.node (17179869184,
    29474426353) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547627659) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184,
    29722996531) (Tr.node (17179869184, 29456210794) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524214015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041909325) (Tr.node (17179869184, 29497683380) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558356520) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch95210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch91625 tailBranch95209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch95211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch95210 tailBranch93418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130342318) (Tr.node (17179869184, 30171648288) (Tr.node
    (17179869184, 29606376434) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503762375) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29941053755) (Tr.node (17179869184,
    29474358275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547582411) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184,
    29722233001) (Tr.node (17179869184, 29456201757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524210725) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30041367731) (Tr.node (17179869184, 29497607169) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558316146) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch95224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch91639 tailBranch95223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch95225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch95224 tailBranch93432

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95237 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130336178) (Tr.node (17179869184, 30170726934) (Tr.node
    (17179869184, 29606347671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503761343) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29940384751) (Tr.node (17179869184,
    29474290206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547526978) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184,
    29721397465) (Tr.node (17179869184, 29456190293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524204810) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040925381) (Tr.node (17179869184, 29497530970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558285873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch95238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch91653 tailBranch95237

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch95239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch95238 tailBranch93446

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95251 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130330046) (Tr.node (17179869184, 30169806104) (Tr.node
    (17179869184, 29606318915) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503760312) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939715988) (Tr.node (17179869184,
    29474222147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547471556) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184,
    29720562182) (Tr.node (17179869184, 29456178831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524198896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040483227) (Tr.node (17179869184, 29497454783) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558255606) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch95252 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch91667 tailBranch95251

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch95253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch95252 tailBranch93460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95265 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130116079) (Tr.node (17179869184, 30169073802) (Tr.node
    (17179869184, 29606300133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503757895) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29939047465) (Tr.node (17179869184,
    29474154099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547404927) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184,
    29719651741) (Tr.node (17179869184, 29456167369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524192983) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30040130131) (Tr.node (17179869184, 29497370090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558233981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch95266 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch91681 tailBranch95265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch95267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch95266 tailBranch93474

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95279 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130109882) (Tr.node (17179869184, 30168154133) (Tr.node
    (17179869184, 29606271395) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503753515) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29938291479) (Tr.node (17179869184,
    29474078903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547349526) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184,
    29718741577) (Tr.node (17179869184, 29456158337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524183685) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039856023) (Tr.node (17179869184, 29497276442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558203730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch95280 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch91695 tailBranch95279

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch95281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch95280 tailBranch93488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130103693) (Tr.node (17179869184, 30167026027) (Tr.node
    (17179869184, 29606242665) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503746592) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29937535764) (Tr.node (17179869184,
    29474010873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547304315) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184,
    29717753113) (Tr.node (17179869184, 29456146879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524177774) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039503274) (Tr.node (17179869184, 29497173393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558182113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch95294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch91709 tailBranch95293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch95295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch95294 tailBranch93502

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95307 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130097512) (Tr.node (17179869184, 30165898562) (Tr.node
    (17179869184, 29606213942) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503739670) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936780320) (Tr.node (17179869184,
    29473942853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547259113) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184,
    29716764950) (Tr.node (17179869184, 29456135423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524171863) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30039150681) (Tr.node (17179869184, 29497070361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558160500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch95308 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch91723 tailBranch95307

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch95309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch95308 tailBranch93516

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95321 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31130005929) (Tr.node (17179869184, 30164980234) (Tr.node
    (17179869184, 29606195172) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503735291) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29936112666) (Tr.node (17179869184,
    29473881636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547213920) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184,
    29715855567) (Tr.node (17179869184, 29456126393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524162572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038876870) (Tr.node (17179869184, 29496957485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558146068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch95322 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch91737 tailBranch95321

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch95323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch95322 tailBranch93530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129914470) (Tr.node (17179869184, 30164249407) (Tr.node
    (17179869184, 29606184242) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503732875) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29935357797) (Tr.node (17179869184,
    29473826861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547158572) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184,
    29715021647) (Tr.node (17179869184, 29456114940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524153282) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038671836) (Tr.node (17179869184, 29496844626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558137368) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch95336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch91751 tailBranch95335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch95337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch95336 tailBranch93544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129908475) (Tr.node (17179869184, 30163684518) (Tr.node
    (17179869184, 29606179043) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503730460) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934690591) (Tr.node (17179869184,
    29473765662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547092044) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184,
    29714259880) (Tr.node (17179869184, 29456100778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524147374) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038466893) (Tr.node (17179869184, 29496741639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558122943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch95350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch91765 tailBranch95349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch95351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch95350 tailBranch93558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129902488) (Tr.node (17179869184, 30163119949) (Tr.node
    (17179869184, 29606173845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503728044) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29934023625) (Tr.node (17179869184,
    29473704472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29547025530) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184,
    29713498344) (Tr.node (17179869184, 29456086617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524141467) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038262040) (Tr.node (17179869184, 29496638669) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558108522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch95364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch91779 tailBranch95363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch95365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch95364 tailBranch93572

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129695072) (Tr.node (17179869184, 30162699669) (Tr.node
    (17179869184, 29606162927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503727012) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29933269632) (Tr.node (17179869184,
    29473643291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546946819) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184,
    29712805614) (Tr.node (17179869184, 29456069460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524132184) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30038057277) (Tr.node (17179869184, 29496525866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558094104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch95378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch91793 tailBranch95377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch95379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch95378 tailBranch93586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31129002071) (Tr.node (17179869184, 30162402297) (Tr.node
    (17179869184, 29606157731) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726783) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29932515910) (Tr.node (17179869184,
    29473575336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546880331) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184,
    29712178394) (Tr.node (17179869184, 29456052306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524122903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037911166) (Tr.node (17179869184, 29496422926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558085409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch95392 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch91807 tailBranch95391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch95393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch95392 tailBranch93600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31127541622) (Tr.node (17179869184, 30161982568) (Tr.node
    (17179869184, 29606146821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726779) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29931669961) (Tr.node (17179869184,
    29473514172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546801655) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184,
    29711551365) (Tr.node (17179869184, 29456035154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524116998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037706610) (Tr.node (17179869184, 29496320003) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558071000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch95406 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch91821 tailBranch95405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch95407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch95406 tailBranch93614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31126083136) (Tr.node (17179869184, 30161563077) (Tr.node
    (17179869184, 29606135914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726776) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29930824316) (Tr.node (17179869184,
    29473453016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546722995) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184,
    29710924525) (Tr.node (17179869184, 29456018005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524111095) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037502144) (Tr.node (17179869184, 29496217095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558056593) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch95420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch91835 tailBranch95419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch95421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch95420 tailBranch93628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125391244) (Tr.node (17179869184, 30161266082) (Tr.node
    (17179869184, 29606130719) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726547) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929978973) (Tr.node (17179869184,
    29473391870) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546631136) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184,
    29710232694) (Tr.node (17179869184, 29455997576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524101820) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037356179) (Tr.node (17179869184, 29496123590) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558042190) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch95434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch91849 tailBranch95433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch95435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch95434 tailBranch93642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95447 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31125182461) (Tr.node (17179869184, 30161070384) (Tr.node
    (17179869184, 29606119819) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726544) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29929036295) (Tr.node (17179869184,
    29473337151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546539295) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184,
    29709472709) (Tr.node (17179869184, 29455973582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524088417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037258840) (Tr.node (17179869184, 29496020716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558020648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch95448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch91863 tailBranch95447

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch95449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch95448 tailBranch93656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95461 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124973956) (Tr.node (17179869184, 30160773788) (Tr.node
    (17179869184, 29606101128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503726189) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29927991057) (Tr.node (17179869184,
    29473288501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546433243) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184,
    29708781276) (Tr.node (17179869184, 29455945737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524075016) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30037113025) (Tr.node (17179869184, 29495908029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29558006250) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch95462 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch91877 tailBranch95461

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch95463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch95462 tailBranch93670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95475 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124765731) (Tr.node (17179869184, 30160477359) (Tr.node
    (17179869184, 29606082443) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503725834) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29926946192) (Tr.node (17179869184,
    29473239859) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546327212) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184,
    29708090053) (Tr.node (17179869184, 29455917896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524061618) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036967274) (Tr.node (17179869184, 29495795360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557991855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch95476 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch91891 tailBranch95475

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch95477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch95476 tailBranch93684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95489 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124758684) (Tr.node (17179869184, 30160181097) (Tr.node
    (17179869184, 29606053889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503724553) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29925793627) (Tr.node (17179869184,
    29473196925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546205961) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184,
    29707330799) (Tr.node (17179869184, 29455885921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524043340) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036763394) (Tr.node (17179869184, 29495682709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557983166) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch95490 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch91905 tailBranch95489

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch95491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch95490 tailBranch93698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124751646) (Tr.node (17179869184, 30159985687) (Tr.node
    (17179869184, 29606025344) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503721770) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29924749471) (Tr.node (17179869184,
    29473153998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29546068475) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184,
    29706639973) (Tr.node (17179869184, 29455853950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524019428) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036559603) (Tr.node (17179869184, 29495579895) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557968780) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch95504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch91919 tailBranch95503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch95505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch95504 tailBranch93712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95517 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124545152) (Tr.node (17179869184, 30159790387) (Tr.node
    (17179869184, 29605984859) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503716910) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29923705688) (Tr.node (17179869184,
    29473105378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545913743) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184,
    29706014305) (Tr.node (17179869184, 29455821983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523989129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036413996) (Tr.node (17179869184, 29495486466) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557954397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch95518 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch91933 tailBranch95517

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch95519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch95518 tailBranch93726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95531 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124338933) (Tr.node (17179869184, 30159595197) (Tr.node
    (17179869184, 29605944385) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503712051) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29922662278) (Tr.node (17179869184,
    29473056766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545759043) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184,
    29705388825) (Tr.node (17179869184, 29455790020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523958835) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036268454) (Tr.node (17179869184, 29495393052) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557940017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch95532 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch91947 tailBranch95531

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch95533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch95532 tailBranch93740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124331758) (Tr.node (17179869184, 30159299789) (Tr.node
    (17179869184, 29605903922) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503709269) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29921511478) (Tr.node (17179869184,
    29473008160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545586093) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591746549) (Tr.node (17179869184,
    29704825204) (Tr.node (17179869184, 29455753642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523921404) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036171260) (Tr.node (17179869184, 29495308569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557918522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298293179)`. -/
def tailBranch95546 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298293179) tailBranch91961 tailBranch95545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch95547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch95546 tailBranch93754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124126528) (Tr.node (17179869184, 30158883621) (Tr.node
    (17179869184, 29605875398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503707987) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29920248110) (Tr.node (17179869184,
    29472965255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545413179) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591675722) (Tr.node (17179869184,
    29704200121) (Tr.node (17179869184, 29455721687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523891120) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036112659) (Tr.node (17179869184, 29495215186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557897032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298216161)`. -/
def tailBranch95560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298216161) tailBranch91975 tailBranch95559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch95561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch95560 tailBranch93768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124119289) (Tr.node (17179869184, 30158588483) (Tr.node
    (17179869184, 29605856725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503706706) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29918867011) (Tr.node (17179869184,
    29472916664) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545240300) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591486353) (Tr.node (17179869184,
    29703510437) (Tr.node (17179869184, 29455693869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523853704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30036015569) (Tr.node (17179869184, 29495130728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557867009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298139460)`. -/
def tailBranch95574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298139460) tailBranch91989 tailBranch95573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch95575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch95574 tailBranch93782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95587 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31124112060) (Tr.node (17179869184, 30158293511) (Tr.node
    (17179869184, 29605838058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503705425) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29917486403) (Tr.node (17179869184,
    29472868081) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29545067457) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591297133) (Tr.node (17179869184,
    29702820961) (Tr.node (17179869184, 29455666054) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523816295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035918522) (Tr.node (17179869184, 29495046283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557836994) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298063073)`. -/
def tailBranch95588 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298063073) tailBranch92003 tailBranch95587

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch95589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch95588 tailBranch93796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123908520) (Tr.node (17179869184, 30158098617) (Tr.node
    (17179869184, 29605827156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503704144) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29916224305) (Tr.node (17179869184,
    29472825193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544875379) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591108062) (Tr.node (17179869184,
    29702063790) (Tr.node (17179869184, 29455642087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523786026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035859967) (Tr.node (17179869184, 29494952947) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557815515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35297986997)`. -/
def tailBranch95602 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35297986997) tailBranch92017 tailBranch95601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch95603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch95602 tailBranch93810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node
    (17179869184, 29605808501) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503703788) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) (Tr.node (17179869184,
    29472787645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544702603) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30591037246) (Tr.node (17179869184,
    29701235799) (Tr.node (17179869184, 29455621681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523748632) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035830212) (Tr.node (17179869184, 29494859625) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557785515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch95616 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch92031 tailBranch95615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch95617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch95616 tailBranch93824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node
    (17179869184, 29605797603) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503702508) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) (Tr.node (17179869184,
    29472750102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544510609) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590848587) (Tr.node (17179869184,
    29700479064) (Tr.node (17179869184, 29455597721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523703366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035800470) (Tr.node (17179869184, 29494756972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557764044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch95630 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch92045 tailBranch95629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch95631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch95630 tailBranch93838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node
    (17179869184, 29605786708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503701228) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) (Tr.node (17179869184,
    29472712565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544318653) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590660077) (Tr.node (17179869184,
    29699722556) (Tr.node (17179869184, 29455573764) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523658108) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035770741) (Tr.node (17179869184, 29494654336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557742578) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch95644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch92059 tailBranch95643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch95645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch95644 tailBranch93852

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95657 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node
    (17179869184, 29605768071) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503698452) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) (Tr.node (17179869184,
    29472680008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544106483) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30590297733) (Tr.node (17179869184,
    29698966276) (Tr.node (17179869184, 29455553365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523620733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035760114) (Tr.node (17179869184, 29494561055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557712603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch95658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch92073 tailBranch95657

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch95659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch95658 tailBranch93866

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95671 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503693608) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) (Tr.node (17179869184,
    29472642483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543914602) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589935674) (Tr.node (17179869184,
    29698277925) (Tr.node (17179869184, 29455529415) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523575493) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035758970) (Tr.node (17179869184, 29494458452) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch95672 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch92087 tailBranch95671

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch95673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch95672 tailBranch93880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95685 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503686126) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) (Tr.node (17179869184,
    29472599637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543702523) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589573898) (Tr.node (17179869184,
    29697654270) (Tr.node (17179869184, 29455501631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523521643) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035757827) (Tr.node (17179869184, 29494365199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch95686 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch92101 tailBranch95685

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch95687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch95686 tailBranch93894

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95699 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503678645) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) (Tr.node (17179869184,
    29472556798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543490488) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589212406) (Tr.node (17179869184,
    29697030802) (Tr.node (17179869184, 29455473851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523467802) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035756685) (Tr.node (17179869184, 29494271960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch95700 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch92115 tailBranch95699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch95701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch95700 tailBranch93908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503667957) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) (Tr.node (17179869184,
    29472513964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543298718) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30589024178) (Tr.node (17179869184,
    29696407521) (Tr.node (17179869184, 29455441954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523413972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035755437) (Tr.node (17179869184, 29494169408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch95714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch92129 tailBranch95713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch95715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch95714 tailBranch93922

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503657271) .nil
    .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) (Tr.node (17179869184,
    29472465464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543086774) .nil .nil)
    .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588836097) (Tr.node (17179869184,
    29695720058) (Tr.node (17179869184, 29455414181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29523350791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30035754298) (Tr.node (17179869184, 29494057103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch95728 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch92143 tailBranch95727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch95729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch95728 tailBranch93936

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch95741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29904043217) (Tr.node (17179869184, 29472410945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542853656) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588764942) (Tr.node (17179869184, 29694965308) (Tr.node (17179869184, 29455382293) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523287622) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035753159) (Tr.node (17179869184, 29493944816) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95741 tailBranch92157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch93950 tailBranch95742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch95755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29903106172) (Tr.node (17179869184, 29472356435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542620586) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588693842) (Tr.node (17179869184, 29694210785) (Tr.node (17179869184, 29455350410) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523224464) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035752020) (Tr.node (17179869184, 29493832545) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95755 tailBranch92171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch93964 tailBranch95756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch95769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29902169460) (Tr.node (17179869184, 29472307953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542408764) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588683808) (Tr.node (17179869184, 29693523901) (Tr.node (17179869184, 29455318531) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523151220) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035741479) (Tr.node (17179869184, 29493730053) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95769 tailBranch92185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch93978 tailBranch95770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch95783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29901329174) (Tr.node (17179869184, 29472265146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542217167) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588612888) (Tr.node (17179869184, 29692837224) (Tr.node (17179869184, 29455290771) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523067146) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035712054) (Tr.node (17179869184, 29493636891) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95783 tailBranch92199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch93992 tailBranch95784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch95797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29900393162) (Tr.node (17179869184, 29472216680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29542005436) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588602844) (Tr.node (17179869184, 29692214934) (Tr.node (17179869184, 29455258901) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522993927) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035654288) (Tr.node (17179869184, 29493552610) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95797 tailBranch92213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94006 tailBranch95798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch95811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29899457480) (Tr.node (17179869184, 29472168221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541793749) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588592807) (Tr.node (17179869184, 29691592831) (Tr.node (17179869184, 29455227035) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522920721) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035596548) (Tr.node (17179869184, 29493468342) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95811 tailBranch92227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94020 tailBranch95812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch95825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29898421055) (Tr.node (17179869184, 29472113754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541582105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588522190) (Tr.node (17179869184, 29691031874) (Tr.node (17179869184, 29455199285) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522857614) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035567140) (Tr.node (17179869184, 29493392506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95825 tailBranch92241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94034 tailBranch95826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch95839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29897278812) (Tr.node (17179869184, 29472052931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541390653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588336395) (Tr.node (17179869184, 29690410163) (Tr.node (17179869184, 29455175366) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522794518) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035556585) (Tr.node (17179869184, 29493324655) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95839 tailBranch92255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94048 tailBranch95840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch95853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29896243084) (Tr.node (17179869184, 29471985404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541218373) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30588150745) (Tr.node (17179869184, 29689849525) (Tr.node (17179869184, 29455147624) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522721357) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035555426) (Tr.node (17179869184, 29493264343) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95853 tailBranch92269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94062 tailBranch95854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch95867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29895207723) (Tr.node (17179869184, 29471917886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29541046128) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587965238) (Tr.node (17179869184, 29689289055) (Tr.node (17179869184, 29455119886) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522648210) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035554267) (Tr.node (17179869184, 29493204040) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95867 tailBranch92283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94076 tailBranch95868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch95881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29894172728) (Tr.node (17179869184, 29471850378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540854802) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587894636) (Tr.node (17179869184, 29688667941) (Tr.node (17179869184, 29455095975) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522585145) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035553109) (Tr.node (17179869184, 29493136224) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95881 tailBranch92297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94090 tailBranch95882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch95895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29893138100) (Tr.node (17179869184, 29471789587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540643401) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587709527) (Tr.node (17179869184, 29687983105) (Tr.node (17179869184, 29455072067) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522512027) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035551918) (Tr.node (17179869184, 29493060455) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95895 tailBranch92311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95897 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94104 tailBranch95896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch95909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29892204491) (Tr.node (17179869184, 29471722099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540432043) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587638966) (Tr.node (17179869184, 29687298475) (Tr.node (17179869184, 29455044341) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522448984) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035550763) (Tr.node (17179869184, 29492992658) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95909 tailBranch92325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94118 tailBranch95910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch95923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29891271214) (Tr.node (17179869184, 29471654622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540220729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587568460) (Tr.node (17179869184, 29686614049) (Tr.node (17179869184, 29455016619) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522385953) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035549608) (Tr.node (17179869184, 29492924872) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95923 tailBranch92339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94132 tailBranch95924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95029 tailBranch95925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch95937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29890237755) (Tr.node (17179869184, 29471587153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29540029548) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587383999) (Tr.node (17179869184, 29685862914) (Tr.node (17179869184, 29454992720) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522312880) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035539128) (Tr.node (17179869184, 29492857096) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95937 tailBranch92353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94146 tailBranch95938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95043 tailBranch95939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch95951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29889099085) (Tr.node (17179869184, 29471526395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539838406) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30587032118) (Tr.node (17179869184, 29685178879) (Tr.node (17179869184, 29454965006) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522239820) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035537972) (Tr.node (17179869184, 29492781378) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95951 tailBranch92367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94160 tailBranch95952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95057 tailBranch95953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch95965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29888066320) (Tr.node (17179869184, 29471471994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539666374) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586847832) (Tr.node (17179869184, 29684558767) (Tr.node (17179869184, 29454933196) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522166774) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035527506) (Tr.node (17179869184, 29492713623) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95965 tailBranch92381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94174 tailBranch95966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95071 tailBranch95967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch95979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29887033919) (Tr.node (17179869184, 29471417600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539494377) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586663690) (Tr.node (17179869184, 29683938840) (Tr.node (17179869184, 29454901389) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522093741) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035517045) (Tr.node (17179869184, 29492645878) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95979 tailBranch92395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94188 tailBranch95980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95085 tailBranch95981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch95993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29885896532) (Tr.node (17179869184, 29471363215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539303360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586593120) (Tr.node (17179869184, 29683379631) (Tr.node (17179869184, 29454865207) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522030761) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035487982) (Tr.node (17179869184, 29492578143) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95993 tailBranch92409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94202 tailBranch95994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch95996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95099 tailBranch95995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch96007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29884649153) (Tr.node (17179869184, 29471308837) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29539092335) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586582628) (Tr.node (17179869184, 29682877976) (Tr.node (17179869184, 29454829029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521957757) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035458931) (Tr.node (17179869184, 29492517922) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96007 tailBranch92423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94216 tailBranch96008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95113 tailBranch96009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch96021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29883402215) (Tr.node (17179869184, 29471260458) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538860313) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586512233) (Tr.node (17179869184, 29682430720) (Tr.node (17179869184, 29454792857) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521894799) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035402028) (Tr.node (17179869184, 29492457710) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96021 tailBranch92437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94230 tailBranch96022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95127 tailBranch96023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch96035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29882155716) (Tr.node (17179869184, 29471212086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538628340) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586441893) (Tr.node (17179869184, 29681983598) (Tr.node (17179869184, 29454756689) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521831852) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035345151) (Tr.node (17179869184, 29492397507) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96035 tailBranch92451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96037 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94244 tailBranch96036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95141 tailBranch96037

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch96049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29880794398) (Tr.node (17179869184, 29471169359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538374392) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586431373) (Tr.node (17179869184, 29681482426) (Tr.node (17179869184, 29454715868) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521778201) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035288297) (Tr.node (17179869184, 29492329818) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96049 tailBranch92465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94258 tailBranch96050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95155 tailBranch96051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch96063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29879548738) (Tr.node (17179869184, 29471131926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29538142509) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586361207) (Tr.node (17179869184, 29680981403) (Tr.node (17179869184, 29454670114) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521715280) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035194422) (Tr.node (17179869184, 29492262140) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96063 tailBranch92479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94272 tailBranch96064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95169 tailBranch96065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch96077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29878413526) (Tr.node (17179869184, 29471089212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537910673) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586350678) (Tr.node (17179869184, 29680423318) (Tr.node (17179869184, 29454619146) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521661647) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30035054333) (Tr.node (17179869184, 29492201963) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96077 tailBranch92493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94286 tailBranch96078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95183 tailBranch96079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch96091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29877278714) (Tr.node (17179869184, 29471046505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537678884) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586340158) (Tr.node (17179869184, 29679865399) (Tr.node (17179869184, 29454568186) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521608024) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034914304) (Tr.node (17179869184, 29492141796) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96091 tailBranch92507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94300 tailBranch96092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95197 tailBranch96093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch96105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29876249078) (Tr.node (17179869184, 29471009086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537468132) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586329645) (Tr.node (17179869184, 29679247413) (Tr.node (17179869184, 29454522449) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521545141) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034718944) (Tr.node (17179869184, 29492081638) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96105 tailBranch92521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94314 tailBranch96106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95211 tailBranch96107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch96119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29875219804) (Tr.node (17179869184, 29470976606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537236442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586259890) (Tr.node (17179869184, 29678566329) (Tr.node (17179869184, 29454476718) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521491536) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034579014) (Tr.node (17179869184, 29492021489) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96119 tailBranch92535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94328 tailBranch96120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95225 tailBranch96121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch96133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29874086265) (Tr.node (17179869184, 29470944130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536982834) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586249368) (Tr.node (17179869184, 29677948693) (Tr.node (17179869184, 29454435925) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521428679) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034439143) (Tr.node (17179869184, 29491953869) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96133 tailBranch92549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94342 tailBranch96134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95239 tailBranch96135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch96147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29872953124) (Tr.node (17179869184, 29470911659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536729278) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586238854) (Tr.node (17179869184, 29677331241) (Tr.node (17179869184, 29454395138) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521365832) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034299333) (Tr.node (17179869184, 29491886258) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96147 tailBranch92563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94356 tailBranch96148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95253 tailBranch96149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch96161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29871924864) (Tr.node (17179869184, 29470883772) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536497722) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586235425) (Tr.node (17179869184, 29676713973) (Tr.node (17179869184, 29454349427) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521312254) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034205615) (Tr.node (17179869184, 29491826136) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96161 tailBranch92577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94370 tailBranch96162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95267 tailBranch96163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch96175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29870996324) (Tr.node (17179869184, 29470860121) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536244273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586187279) (Tr.node (17179869184, 29676156946) (Tr.node (17179869184, 29454298513) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521249433) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034148773) (Tr.node (17179869184, 29491758548) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96175 tailBranch92591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94384 tailBranch96176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch95281 tailBranch96177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch96189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29869968822) (Tr.node (17179869184, 29470840355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536012807) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586042853) (Tr.node (17179869184, 29675657035) (Tr.node (17179869184, 29454242116) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521195873) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30034055152) (Tr.node (17179869184, 29491698442) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96189 tailBranch92605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94398 tailBranch96190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch96192 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch95295 tailBranch96191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch96203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29868941680) (Tr.node (17179869184, 29470820592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535781389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585898538) (Tr.node (17179869184, 29675157272) (Tr.node (17179869184, 29454185727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521142323) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033961572) (Tr.node (17179869184, 29491638346) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96203 tailBranch92619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94412 tailBranch96204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch96206 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch95309 tailBranch96205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch96217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29867810715) (Tr.node (17179869184, 29470796953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535528105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585850394) (Tr.node (17179869184, 29674711473) (Tr.node (17179869184, 29454134832) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521088783) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033904775) (Tr.node (17179869184, 29491585290) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96217 tailBranch92633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94426 tailBranch96218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch96220 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch95323 tailBranch96219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch96231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29866680147) (Tr.node (17179869184, 29470769090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535296776) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585802288) (Tr.node (17179869184, 29674265806) (Tr.node (17179869184, 29454078459) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521043756) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033875606) (Tr.node (17179869184, 29491538833) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96231 tailBranch92647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94440 tailBranch96232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch96234 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch95337 tailBranch96233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch96245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29865440912) (Tr.node (17179869184, 29470736660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535086400) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585798773) (Tr.node (17179869184, 29673870962) (Tr.node (17179869184, 29454027577) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520990238) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033864932) (Tr.node (17179869184, 29491492383) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96245 tailBranch92661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96247 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94454 tailBranch96246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch96248 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch95351 tailBranch96247

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch96259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29864202112) (Tr.node (17179869184, 29470704235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534876066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585795261) (Tr.node (17179869184, 29673476236) (Tr.node (17179869184, 29453976701) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520936729) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033854263) (Tr.node (17179869184, 29491445940) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96259 tailBranch92675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94468 tailBranch96260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch96262 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch95365 tailBranch96261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch96273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29862963746) (Tr.node (17179869184, 29470666897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534665775) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585785189) (Tr.node (17179869184, 29673030998) (Tr.node (17179869184, 29453925832) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520891724) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033852972) (Tr.node (17179869184, 29491405653) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96273 tailBranch92689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94482 tailBranch96274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch96276 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch95379 tailBranch96275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch96287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29861834650) (Tr.node (17179869184, 29470629566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534434649) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585717726) (Tr.node (17179869184, 29672585892) (Tr.node (17179869184, 29453869492) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520838237) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033842318) (Tr.node (17179869184, 29491371083) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96287 tailBranch92703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94496 tailBranch96288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch96290 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch95393 tailBranch96289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch96301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29860809707) (Tr.node (17179869184, 29470586979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534224440) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585707646) (Tr.node (17179869184, 29672191488) (Tr.node (17179869184, 29453807402) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520784759) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033841027) (Tr.node (17179869184, 29491341789) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96301 tailBranch92717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94510 tailBranch96302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch96304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch95407 tailBranch96303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch96315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29859785122) (Tr.node (17179869184, 29470544399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534014273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585697573) (Tr.node (17179869184, 29671797201) (Tr.node (17179869184, 29453745320) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520731292) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033839736) (Tr.node (17179869184, 29491312501) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96315 tailBranch92731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94524 tailBranch96316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch96318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch95421 tailBranch96317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch96329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29858657286) (Tr.node (17179869184, 29470507082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533804150) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585694145) (Tr.node (17179869184, 29671352522) (Tr.node (17179869184, 29453677212) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520686316) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033838759) (Tr.node (17179869184, 29491277948) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96329 tailBranch92745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94538 tailBranch96330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch96332 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch95435 tailBranch96331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch96343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29857633383) (Tr.node (17179869184, 29470474680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533613928) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585684112) (Tr.node (17179869184, 29670958454) (Tr.node (17179869184, 29453602802) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520641349) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033837471) (Tr.node (17179869184, 29491248668) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96343 tailBranch92759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94552 tailBranch96344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch96346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch95449 tailBranch96345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch96357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29856708323) (Tr.node (17179869184, 29470437374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533403894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585674086) (Tr.node (17179869184, 29670611914) (Tr.node (17179869184, 29453534712) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520604134) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033836497) (Tr.node (17179869184, 29491224223) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96357 tailBranch92773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94566 tailBranch96358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch96360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch95463 tailBranch96359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch96371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29855783586) (Tr.node (17179869184, 29470400074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533193904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585664067) (Tr.node (17179869184, 29670265476) (Tr.node (17179869184, 29453466631) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520566927) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033835523) (Tr.node (17179869184, 29491199781) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96371 tailBranch92787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94580 tailBranch96372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch96374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch95477 tailBranch96373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96374 tailBranch95926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch96385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29854760827) (Tr.node (17179869184, 29470362779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533003790) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585654057) (Tr.node (17179869184, 29669963461) (Tr.node (17179869184, 29453404586) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520536734) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033834549) (Tr.node (17179869184, 29491179736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96385 tailBranch92801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94594 tailBranch96386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch96388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch95491 tailBranch96387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96388 tailBranch95940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch96399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29853738425) (Tr.node (17179869184, 29470325489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532832558) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585587496) (Tr.node (17179869184, 29669702798) (Tr.node (17179869184, 29453342551) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520499541) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033833576) (Tr.node (17179869184, 29491155303) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96399 tailBranch92815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94608 tailBranch96400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch96402 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch95505 tailBranch96401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96402 tailBranch95954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch96413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29852814591) (Tr.node (17179869184, 29470282957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532642526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585577477) (Tr.node (17179869184, 29669442212) (Tr.node (17179869184, 29453274499) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520469358) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033823950) (Tr.node (17179869184, 29491126049) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96413 tailBranch92829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94622 tailBranch96414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch96416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch95519 tailBranch96415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch96417 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch96416 tailBranch95968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch96427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29851891078) (Tr.node (17179869184, 29470240431) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532452533) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585567465) (Tr.node (17179869184, 29669181704) (Tr.node (17179869184, 29453206456) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520439181) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033814328) (Tr.node (17179869184, 29491096800) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96427 tailBranch92843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94636 tailBranch96428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch96430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch95533 tailBranch96429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch96431 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch96430 tailBranch95982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch96441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29850869817) (Tr.node (17179869184, 29470192322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532262578) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585501177) (Tr.node (17179869184, 29668880084) (Tr.node (17179869184, 29453144443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520409009) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033813352) (Tr.node (17179869184, 29491062300) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96441 tailBranch92857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94650 tailBranch96442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch96444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch95547 tailBranch96443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch96445 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch96444 tailBranch95996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch96455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849946916) (Tr.node (17179869184, 29470144219) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532072662) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585329257) (Tr.node (17179869184, 29668619718) (Tr.node (17179869184, 29453088179) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520371848) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033803744) (Tr.node (17179869184, 29491027806) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96455 tailBranch92871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94664 tailBranch96456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch96458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch95561 tailBranch96457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch96459 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch96458 tailBranch96010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch96469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849117331) (Tr.node (17179869184, 29470090191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531862999) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585157466) (Tr.node (17179869184, 29668318290) (Tr.node (17179869184, 29453031923) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520334694) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033776601) (Tr.node (17179869184, 29490987631) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96469 tailBranch92885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94678 tailBranch96470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch96472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch95575 tailBranch96471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch96473 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch96472 tailBranch96024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch96483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29848288036) (Tr.node (17179869184, 29470036171) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531653379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584985804) (Tr.node (17179869184, 29668016951) (Tr.node (17179869184, 29452975675) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520297546) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033749470) (Tr.node (17179869184, 29490947462) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96483 tailBranch92899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94692 tailBranch96484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch96486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch95589 tailBranch96485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch96487 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch96486 tailBranch96038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch96497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29847546965) (Tr.node (17179869184, 29469975886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531463570) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584659877) (Tr.node (17179869184, 29667715701) (Tr.node (17179869184, 29452924891) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520252691) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033695949) (Tr.node (17179869184, 29490907300) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96497 tailBranch92913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94706 tailBranch96498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch96500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch95603 tailBranch96499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch96501 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch96500 tailBranch96052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch96511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846889101) (Tr.node (17179869184, 29469915610) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531254039) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584488376) (Tr.node (17179869184, 29667455607) (Tr.node (17179869184, 29452868659) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520199405) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033642450) (Tr.node (17179869184, 29490861030) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96511 tailBranch92927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94720 tailBranch96512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch96514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch95617 tailBranch96513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch96515 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch96514 tailBranch96066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch96525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846231466) (Tr.node (17179869184, 29469848729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531064305) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584422023) (Tr.node (17179869184, 29667154548) (Tr.node (17179869184, 29452812433) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520154565) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033615334) (Tr.node (17179869184, 29490820879) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96525 tailBranch92941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94734 tailBranch96526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch96528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch95631 tailBranch96527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch96529 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch96528 tailBranch96080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch96539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29845574060) (Tr.node (17179869184, 29469781858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530874608) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584355719) (Tr.node (17179869184, 29666853578) (Tr.node (17179869184, 29452756216) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520109733) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 30033588230) (Tr.node (17179869184, 29490780734) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch96539 tailBranch92955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch96541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch94748 tailBranch96540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch96542 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch95645 tailBranch96541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch96543 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch96542 tailBranch96094

end TernaryGoldbach.MinorArcs.G2TailNum
