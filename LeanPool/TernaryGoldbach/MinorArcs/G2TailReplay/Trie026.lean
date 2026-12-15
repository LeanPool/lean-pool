/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie024
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie025
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node
    (17179869184, 29605749440) (Tr.node (17179869184, 29450035642) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503693608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29909684861) (Tr.node (17179869184, 29472642483) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543914602) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589935674) (Tr.node (17179869184, 29698277925) (Tr.node (17179869184,
    29455529415) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523575493) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035758970) (Tr.node (17179869184, 29494458452)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557672707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch102840 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch99255 tailBranch102839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch102841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch102840 tailBranch101048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node
    (17179869184, 29605721014) (Tr.node (17179869184, 29450035579) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503686126) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29908425374) (Tr.node (17179869184, 29472599637) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543702523) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589573898) (Tr.node (17179869184, 29697654270) (Tr.node (17179869184,
    29455501631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523521643) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035757827) (Tr.node (17179869184, 29494365199)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557632821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch102854 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch99269 tailBranch102853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch102855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch102854 tailBranch101062

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102867 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node
    (17179869184, 29605692595) (Tr.node (17179869184, 29450035516) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503678645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29907166335) (Tr.node (17179869184, 29472556798) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543490488) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589212406) (Tr.node (17179869184, 29697030802) (Tr.node (17179869184,
    29455473851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523467802) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035756685) (Tr.node (17179869184, 29494271960)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557592943) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch102868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch99283 tailBranch102867

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch102869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch102868 tailBranch101076

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102881 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node
    (17179869184, 29605673973) (Tr.node (17179869184, 29450035165) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503667957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29906019857) (Tr.node (17179869184, 29472513964) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543298718) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30589024178) (Tr.node (17179869184, 29696407521) (Tr.node (17179869184,
    29455441954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523413972) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035755437) (Tr.node (17179869184, 29494169408)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557541744) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch102882 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch99297 tailBranch102881

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch102883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch102882 tailBranch101090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102895 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node
    (17179869184, 29605645572) (Tr.node (17179869184, 29450035103) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29503657271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node
    (17179869184, 29904980595) (Tr.node (17179869184, 29472465464) .nil .nil) .nil) (Tr.node (1,
    0) (Tr.node (17179869184, 29543086774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node
    (17179869184, 30588836097) (Tr.node (17179869184, 29695720058) (Tr.node (17179869184,
    29455414181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523350791) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035754298) (Tr.node (17179869184, 29494057103)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557490558) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch102896 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch99311 tailBranch102895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch102897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch102896 tailBranch101104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch102909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) (Tr.node (17179869184, 31119267377) (Tr.node (17179869184,
    30154024402) (Tr.node (17179869184, 29605626958) (Tr.node (17179869184, 29450035040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503646587) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29904043217) (Tr.node (17179869184, 29472410945) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588764942) (Tr.node (17179869184, 29694965308) (Tr.node (17179869184,
    29455382293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523287622) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035753159) (Tr.node (17179869184, 29493944816)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557450703) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102909 tailBranch99325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101118 tailBranch102910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch102923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) (Tr.node (17179869184, 31119259013) (Tr.node (17179869184,
    30153313142) (Tr.node (17179869184, 29605608349) (Tr.node (17179869184, 29450034977) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503635905) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29903106172) (Tr.node (17179869184, 29472356435) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588693842) (Tr.node (17179869184, 29694210785) (Tr.node (17179869184,
    29455350410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523224464) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035752020) (Tr.node (17179869184, 29493832545)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557410857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102923 tailBranch99339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101132 tailBranch102924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102029 tailBranch102925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch102937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) (Tr.node (17179869184, 31119057372) (Tr.node (17179869184,
    30152761609) (Tr.node (17179869184, 29605597460) (Tr.node (17179869184, 29450034627) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503621450) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29902169460) (Tr.node (17179869184, 29472307953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588683808) (Tr.node (17179869184, 29693523901) (Tr.node (17179869184,
    29455318531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523151220) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035741479) (Tr.node (17179869184, 29493730053)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557380918) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102937 tailBranch99353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101146 tailBranch102938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102043 tailBranch102939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch102951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) (Tr.node (17179869184, 31119048945) (Tr.node (17179869184,
    30152349376) (Tr.node (17179869184, 29605578863) (Tr.node (17179869184, 29450034276) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503610770) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29901329174) (Tr.node (17179869184, 29472265146) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588612888) (Tr.node (17179869184, 29692837224) (Tr.node (17179869184,
    29455290771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29523067146) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035712054) (Tr.node (17179869184, 29493636891)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557341093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102951 tailBranch99367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101160 tailBranch102952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102057 tailBranch102953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch102965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) (Tr.node (17179869184, 31118978974) (Tr.node (17179869184,
    30152056080) (Tr.node (17179869184, 29605560271) (Tr.node (17179869184, 29450034214) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503603295) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29900393162) (Tr.node (17179869184, 29472216680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588602844) (Tr.node (17179869184, 29692214934) (Tr.node (17179869184,
    29455258901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522993927) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035654288) (Tr.node (17179869184, 29493552610)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557289979) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102965 tailBranch99381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101174 tailBranch102966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102071 tailBranch102967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch102979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) (Tr.node (17179869184, 31118909093) (Tr.node (17179869184,
    30151762947) (Tr.node (17179869184, 29605541683) (Tr.node (17179869184, 29450034151) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503595821) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29899457480) (Tr.node (17179869184, 29472168221) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588592807) (Tr.node (17179869184, 29691592831) (Tr.node (17179869184,
    29455227035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522920721) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035596548) (Tr.node (17179869184, 29493468342)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557238876) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102979 tailBranch99395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101188 tailBranch102980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102085 tailBranch102981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch102993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) (Tr.node (17179869184, 31118900866) (Tr.node (17179869184,
    30151568355) (Tr.node (17179869184, 29605530801) (Tr.node (17179869184, 29450034143) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503590979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29898421055) (Tr.node (17179869184, 29472113754) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588522190) (Tr.node (17179869184, 29691031874) (Tr.node (17179869184,
    29455199285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522857614) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035567140) (Tr.node (17179869184, 29493392506)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557175090) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102993 tailBranch99409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101202 tailBranch102994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch102996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102099 tailBranch102995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch103007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) (Tr.node (17179869184, 29450034134) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503583508) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29897278812) (Tr.node (17179869184, 29472052931) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588336395) (Tr.node (17179869184, 29690410163) (Tr.node (17179869184,
    29455175366) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522794518) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) (Tr.node (17179869184, 29493324655)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103007 tailBranch99423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101216 tailBranch103008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102113 tailBranch103009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch103021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) (Tr.node (17179869184, 29450034126) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503576039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29896243084) (Tr.node (17179869184, 29471985404) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30588150745) (Tr.node (17179869184, 29689849525) (Tr.node (17179869184,
    29455147624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522721357) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) (Tr.node (17179869184, 29493264343)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103021 tailBranch99437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101230 tailBranch103022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102127 tailBranch103023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch103035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) (Tr.node (17179869184, 29450034118) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503568570) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29895207723) (Tr.node (17179869184, 29471917886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587965238) (Tr.node (17179869184, 29689289055) (Tr.node (17179869184,
    29455119886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522648210) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) (Tr.node (17179869184, 29493204040)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103035 tailBranch99451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103037 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101244 tailBranch103036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102141 tailBranch103037

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch103049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) (Tr.node (17179869184, 29450034055) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503557907) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29894172728) (Tr.node (17179869184, 29471850378) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587894636) (Tr.node (17179869184, 29688667941) (Tr.node (17179869184,
    29455095975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522585145) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) (Tr.node (17179869184, 29493136224)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103049 tailBranch99465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101258 tailBranch103050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102155 tailBranch103051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch103063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) (Tr.node (17179869184, 29450033706) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503543485) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29893138100) (Tr.node (17179869184, 29471789587) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587709527) (Tr.node (17179869184, 29687983105) (Tr.node (17179869184,
    29455072067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522512027) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) (Tr.node (17179869184, 29493060455)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103063 tailBranch99479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101272 tailBranch103064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102169 tailBranch103065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch103077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) (Tr.node (17179869184, 29450033357) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503532825) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29892204491) (Tr.node (17179869184, 29471722099) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587638966) (Tr.node (17179869184, 29687298475) (Tr.node (17179869184,
    29455044341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522448984) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) (Tr.node (17179869184, 29492992658)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103077 tailBranch99493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101286 tailBranch103078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102183 tailBranch103079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch103091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) (Tr.node (17179869184, 29450033008) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503522167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29891271214) (Tr.node (17179869184, 29471654622) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587568460) (Tr.node (17179869184, 29686614049) (Tr.node (17179869184,
    29455016619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522385953) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) (Tr.node (17179869184, 29492924872)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103091 tailBranch99507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101300 tailBranch103092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102197 tailBranch103093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch103105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) (Tr.node (17179869184, 29450032140) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503507753) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29890237755) (Tr.node (17179869184, 29471587153) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587383999) (Tr.node (17179869184, 29685862914) (Tr.node (17179869184,
    29454992720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522312880) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) (Tr.node (17179869184, 29492857096)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103105 tailBranch99521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101314 tailBranch103106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102211 tailBranch103107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch103119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) (Tr.node (17179869184, 29450031273) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503489019) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29889099085) (Tr.node (17179869184, 29471526395) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30587032118) (Tr.node (17179869184, 29685178879) (Tr.node (17179869184,
    29454965006) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522239820) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) (Tr.node (17179869184, 29492781378)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103119 tailBranch99535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101328 tailBranch103120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102225 tailBranch103121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch103133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) (Tr.node (17179869184, 29450029657) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503465401) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29888066320) (Tr.node (17179869184, 29471471994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586847832) (Tr.node (17179869184, 29684558767) (Tr.node (17179869184,
    29454933196) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522166774) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) (Tr.node (17179869184, 29492713623)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103133 tailBranch99549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101342 tailBranch103134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102239 tailBranch103135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch103147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) (Tr.node (17179869184, 29450028040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503441786) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29887033919) (Tr.node (17179869184, 29471417600) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586663690) (Tr.node (17179869184, 29683938840) (Tr.node (17179869184,
    29454901389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522093741) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) (Tr.node (17179869184, 29492645878)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103147 tailBranch99563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101356 tailBranch103148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102253 tailBranch103149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch103161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) (Tr.node (17179869184, 29450025443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503423060) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29885896532) (Tr.node (17179869184, 29471363215) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586593120) (Tr.node (17179869184, 29683379631) (Tr.node (17179869184,
    29454865207) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522030761) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) (Tr.node (17179869184, 29492578143)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103161 tailBranch99577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101370 tailBranch103162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102267 tailBranch103163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch103175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) (Tr.node (17179869184, 29450021635) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503408654) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29884649153) (Tr.node (17179869184, 29471308837) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586582628) (Tr.node (17179869184, 29682877976) (Tr.node (17179869184,
    29454829029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521957757) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) (Tr.node (17179869184, 29492517922)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103175 tailBranch99591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101384 tailBranch103176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102281 tailBranch103177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch103189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) (Tr.node (17179869184, 29450016385) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503389935) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29883402215) (Tr.node (17179869184, 29471260458) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586512233) (Tr.node (17179869184, 29682430720) (Tr.node (17179869184,
    29454792857) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521894799) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) (Tr.node (17179869184, 29492457710)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103189 tailBranch99605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101398 tailBranch103190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102295 tailBranch103191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch103203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) (Tr.node (17179869184, 29450011135) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503371219) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29882155716) (Tr.node (17179869184, 29471212086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586441893) (Tr.node (17179869184, 29681983598) (Tr.node (17179869184,
    29454756689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521831852) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) (Tr.node (17179869184, 29492397507)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103203 tailBranch99619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101412 tailBranch103204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103206 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102309 tailBranch103205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch103217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) (Tr.node (17179869184, 29450007328) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503356819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29880794398) (Tr.node (17179869184, 29471169359) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586431373) (Tr.node (17179869184, 29681482426) (Tr.node (17179869184,
    29454715868) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521778201) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) (Tr.node (17179869184, 29492329818)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103217 tailBranch99633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101426 tailBranch103218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102323 tailBranch103219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch103231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) (Tr.node (17179869184, 29450002079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503346169) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29879548738) (Tr.node (17179869184, 29471131926) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586361207) (Tr.node (17179869184, 29680981403) (Tr.node (17179869184,
    29454670114) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521715280) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) (Tr.node (17179869184, 29492262140)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103231 tailBranch99647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101440 tailBranch103232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102337 tailBranch103233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch103245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) (Tr.node (17179869184, 29449995160) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503338704) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29878413526) (Tr.node (17179869184, 29471089212) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586350678) (Tr.node (17179869184, 29680423318) (Tr.node (17179869184,
    29454619146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521661647) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) (Tr.node (17179869184, 29492201963)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103245 tailBranch99661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103247 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101454 tailBranch103246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102351 tailBranch103247

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch103259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) (Tr.node (17179869184, 29449988241) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503331240) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29877278714) (Tr.node (17179869184, 29471046505) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586340158) (Tr.node (17179869184, 29679865399) (Tr.node (17179869184,
    29454568186) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521608024) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) (Tr.node (17179869184, 29492141796)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103259 tailBranch99675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101468 tailBranch103260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103262 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102365 tailBranch103261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch103273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) (Tr.node (17179869184, 29449982994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29876249078) (Tr.node (17179869184, 29471009086) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586329645) (Tr.node (17179869184, 29679247413) (Tr.node (17179869184,
    29454522449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521545141) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) (Tr.node (17179869184, 29492081638)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103273 tailBranch99689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101482 tailBranch103274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103276 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102379 tailBranch103275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch103287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) (Tr.node (17179869184, 29449976078) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29875219804) (Tr.node (17179869184, 29470976606) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586259890) (Tr.node (17179869184, 29678566329) (Tr.node (17179869184,
    29454476718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521491536) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) (Tr.node (17179869184, 29492021489)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103287 tailBranch99703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101496 tailBranch103288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102393 tailBranch103289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch103301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) (Tr.node (17179869184, 29449967261) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29874086265) (Tr.node (17179869184, 29470944130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586249368) (Tr.node (17179869184, 29677948693) (Tr.node (17179869184,
    29454435925) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521428679) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) (Tr.node (17179869184, 29491953869)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103301 tailBranch99717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101510 tailBranch103302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102407 tailBranch103303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch103315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) (Tr.node (17179869184, 29449958445) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29872953124) (Tr.node (17179869184, 29470911659) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586238854) (Tr.node (17179869184, 29677331241) (Tr.node (17179869184,
    29454395138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521365832) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) (Tr.node (17179869184, 29491886258)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103315 tailBranch99731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101524 tailBranch103316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102421 tailBranch103317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch103329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) (Tr.node (17179869184, 29449949630) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29871924864) (Tr.node (17179869184, 29470883772) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586235425) (Tr.node (17179869184, 29676713973) (Tr.node (17179869184,
    29454349427) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521312254) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) (Tr.node (17179869184, 29491826136)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103329 tailBranch99745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101538 tailBranch103330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103332 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102435 tailBranch103331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch103343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) (Tr.node (17179869184, 29449938686) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29870996324) (Tr.node (17179869184, 29470860121) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586187279) (Tr.node (17179869184, 29676156946) (Tr.node (17179869184,
    29454298513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521249433) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) (Tr.node (17179869184, 29491758548)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103343 tailBranch99759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101552 tailBranch103344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102449 tailBranch103345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch103357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) (Tr.node (17179869184, 29449929873) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29869968822) (Tr.node (17179869184, 29470840355) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30586042853) (Tr.node (17179869184, 29675657035) (Tr.node (17179869184,
    29454242116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521195873) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) (Tr.node (17179869184, 29491698442)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103357 tailBranch99773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101566 tailBranch103358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch103360 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch102463 tailBranch103359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch103371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) (Tr.node (17179869184, 29449921062) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29868941680) (Tr.node (17179869184, 29470820592) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585898538) (Tr.node (17179869184, 29675157272) (Tr.node (17179869184,
    29454185727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521142323) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) (Tr.node (17179869184, 29491638346)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103371 tailBranch99787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101580 tailBranch103372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch103374 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch102477 tailBranch103373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103374 tailBranch102926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch103385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) (Tr.node (17179869184, 29449914149) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29867810715) (Tr.node (17179869184, 29470796953) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585850394) (Tr.node (17179869184, 29674711473) (Tr.node (17179869184,
    29454134832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521088783) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) (Tr.node (17179869184, 29491585290)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103385 tailBranch99801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101594 tailBranch103386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch103388 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch102491 tailBranch103387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103388 tailBranch102940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch103399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) (Tr.node (17179869184, 29449905340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29866680147) (Tr.node (17179869184, 29470769090) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585802288) (Tr.node (17179869184, 29674265806) (Tr.node (17179869184,
    29454078459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521043756) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) (Tr.node (17179869184, 29491538833)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103399 tailBranch99815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101608 tailBranch103400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch103402 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch102505 tailBranch103401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103402 tailBranch102954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch103413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) (Tr.node (17179869184, 29449898429) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29865440912) (Tr.node (17179869184, 29470736660) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585798773) (Tr.node (17179869184, 29673870962) (Tr.node (17179869184,
    29454027577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520990238) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) (Tr.node (17179869184, 29491492383)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103413 tailBranch99829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101622 tailBranch103414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch103416 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch102519 tailBranch103415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103416 tailBranch102968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch103427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) (Tr.node (17179869184, 29449891519) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29864202112) (Tr.node (17179869184, 29470704235) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585795261) (Tr.node (17179869184, 29673476236) (Tr.node (17179869184,
    29453976701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520936729) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) (Tr.node (17179869184, 29491445940)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103427 tailBranch99843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101636 tailBranch103428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch103430 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch102533 tailBranch103429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103430 tailBranch102982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch103441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) (Tr.node (17179869184, 29449882714) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29862963746) (Tr.node (17179869184, 29470666897) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585785189) (Tr.node (17179869184, 29673030998) (Tr.node (17179869184,
    29453925832) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520891724) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) (Tr.node (17179869184, 29491405653)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103441 tailBranch99857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101650 tailBranch103442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch103444 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch102547 tailBranch103443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103444 tailBranch102996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch103455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) (Tr.node (17179869184, 29449873910) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29861834650) (Tr.node (17179869184, 29470629566) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585717726) (Tr.node (17179869184, 29672585892) (Tr.node (17179869184,
    29453869492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520838237) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) (Tr.node (17179869184, 29491371083)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103455 tailBranch99871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101664 tailBranch103456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch103458 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch102561 tailBranch103457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103458 tailBranch103010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch103469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) (Tr.node (17179869184, 29449865106) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29860809707) (Tr.node (17179869184, 29470586979) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585707646) (Tr.node (17179869184, 29672191488) (Tr.node (17179869184,
    29453807402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520784759) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) (Tr.node (17179869184, 29491341789)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103469 tailBranch99885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103471 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101678 tailBranch103470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch103472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch102575 tailBranch103471

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103472 tailBranch103024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch103483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) (Tr.node (17179869184, 29449856304) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29859785122) (Tr.node (17179869184, 29470544399) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585697573) (Tr.node (17179869184, 29671797201) (Tr.node (17179869184,
    29453745320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520731292) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) (Tr.node (17179869184, 29491312501)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103483 tailBranch99899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103485 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101692 tailBranch103484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch103486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch102589 tailBranch103485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103486 tailBranch103038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch103497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) (Tr.node (17179869184, 29449849398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29858657286) (Tr.node (17179869184, 29470507082) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585694145) (Tr.node (17179869184, 29671352522) (Tr.node (17179869184,
    29453677212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520686316) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) (Tr.node (17179869184, 29491277948)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103497 tailBranch99913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101706 tailBranch103498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch103500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch102603 tailBranch103499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103500 tailBranch103052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch103511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) (Tr.node (17179869184, 29449844157) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29857633383) (Tr.node (17179869184, 29470474680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585684112) (Tr.node (17179869184, 29670958454) (Tr.node (17179869184,
    29453602802) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520641349) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) (Tr.node (17179869184, 29491248668)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103511 tailBranch99927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101720 tailBranch103512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch103514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch102617 tailBranch103513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103514 tailBranch103066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch103525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) (Tr.node (17179869184, 29449840352) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29856708323) (Tr.node (17179869184, 29470437374) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585674086) (Tr.node (17179869184, 29670611914) (Tr.node (17179869184,
    29453534712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520604134) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) (Tr.node (17179869184, 29491224223)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103525 tailBranch99941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101734 tailBranch103526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch103528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch102631 tailBranch103527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103528 tailBranch103080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch103539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) (Tr.node (17179869184, 29449836547) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29855783586) (Tr.node (17179869184, 29470400074) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585664067) (Tr.node (17179869184, 29670265476) (Tr.node (17179869184,
    29453466631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520566927) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) (Tr.node (17179869184, 29491199781)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103539 tailBranch99955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101748 tailBranch103540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch103542 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch102645 tailBranch103541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103542 tailBranch103094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch103553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) (Tr.node (17179869184, 29449833948) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29854760827) (Tr.node (17179869184, 29470362779) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585654057) (Tr.node (17179869184, 29669963461) (Tr.node (17179869184,
    29453404586) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520536734) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) (Tr.node (17179869184, 29491179736)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103553 tailBranch99969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101762 tailBranch103554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch103556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch102659 tailBranch103555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103556 tailBranch103108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch103567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) (Tr.node (17179869184, 29449830145) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29853738425) (Tr.node (17179869184, 29470325489) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) (Tr.node (17179869184,
    29453342551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520499541) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) (Tr.node (17179869184, 29491155303)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103567 tailBranch99983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101776 tailBranch103568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch103570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch102673 tailBranch103569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103570 tailBranch103122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch103581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) (Tr.node (17179869184, 29449826342) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29852814591) (Tr.node (17179869184, 29470282957) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) (Tr.node (17179869184,
    29453274499) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520469358) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) (Tr.node (17179869184, 29491126049)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103581 tailBranch99997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101790 tailBranch103582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch103584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch102687 tailBranch103583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch103585 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch103584 tailBranch103136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch103595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) (Tr.node (17179869184, 29449822539) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29851891078) (Tr.node (17179869184, 29470240431) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) (Tr.node (17179869184,
    29453206456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520439181) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) (Tr.node (17179869184, 29491096800)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103595 tailBranch100011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101804 tailBranch103596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch103598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch102701 tailBranch103597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch103599 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch103598 tailBranch103150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103599 tailBranch103375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch103609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) (Tr.node (17179869184, 29449819942) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29850869817) (Tr.node (17179869184, 29470192322) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) (Tr.node (17179869184,
    29453144443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520409009) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) (Tr.node (17179869184, 29491062300)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103609 tailBranch100025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101818 tailBranch103610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch103612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch102715 tailBranch103611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch103613 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch103612 tailBranch103164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103613 tailBranch103389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch103623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) (Tr.node (17179869184, 29449817344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29849946916) (Tr.node (17179869184, 29470144219) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) (Tr.node (17179869184,
    29453088179) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520371848) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) (Tr.node (17179869184, 29491027806)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103623 tailBranch100039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101832 tailBranch103624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch103626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch102729 tailBranch103625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch103627 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch103626 tailBranch103178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103627 tailBranch103403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch103637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) (Tr.node (17179869184, 29449814747) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29849117331) (Tr.node (17179869184, 29470090191) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) (Tr.node (17179869184,
    29453031923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520334694) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) (Tr.node (17179869184, 29490987631)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103637 tailBranch100053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101846 tailBranch103638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch103640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch102743 tailBranch103639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch103641 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch103640 tailBranch103192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103641 tailBranch103417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch103651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) (Tr.node (17179869184, 29449812150) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29848288036) (Tr.node (17179869184, 29470036171) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) (Tr.node (17179869184,
    29452975675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520297546) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) (Tr.node (17179869184, 29490947462)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103651 tailBranch100067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101860 tailBranch103652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch103654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch102757 tailBranch103653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch103655 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch103654 tailBranch103206

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103655 tailBranch103431

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch103665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) (Tr.node (17179869184, 29449810528) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29847546965) (Tr.node (17179869184, 29469975886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) (Tr.node (17179869184,
    29452924891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520252691) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) (Tr.node (17179869184, 29490907300)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103665 tailBranch100081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101874 tailBranch103666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch103668 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch102771 tailBranch103667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch103669 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch103668 tailBranch103220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103669 tailBranch103445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch103679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) (Tr.node (17179869184, 29449809653) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29846889101) (Tr.node (17179869184, 29469915610) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) (Tr.node (17179869184,
    29452868659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520199405) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) (Tr.node (17179869184, 29490861030)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103679 tailBranch100095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101888 tailBranch103680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch103682 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch102785 tailBranch103681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch103683 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch103682 tailBranch103234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103683 tailBranch103459

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch103693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) (Tr.node (17179869184, 29449809295) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29846231466) (Tr.node (17179869184, 29469848729) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) (Tr.node (17179869184,
    29452812433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520154565) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) (Tr.node (17179869184, 29490820879)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103693 tailBranch100109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101902 tailBranch103694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch103696 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch102799 tailBranch103695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch103697 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch103696 tailBranch103248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch103698 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch103697 tailBranch103473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch103707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) (Tr.node (17179869184, 29449808938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29845574060) (Tr.node (17179869184, 29469781858) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) (Tr.node (17179869184,
    29452756216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520109733) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) (Tr.node (17179869184, 29490780734)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103707 tailBranch100123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101916 tailBranch103708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch103710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch102813 tailBranch103709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch103711 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch103710 tailBranch103262

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch103712 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch103711 tailBranch103487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103712 tailBranch103600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch103721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) (Tr.node (17179869184, 29449808063) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29844916883) (Tr.node (17179869184, 29469708042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) (Tr.node (17179869184,
    29452705457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520056479) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) (Tr.node (17179869184, 29490746271)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103722 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103721 tailBranch100137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103723 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101930 tailBranch103722

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch103724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch102827 tailBranch103723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch103725 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch103724 tailBranch103276

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch103726 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch103725 tailBranch103501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103726 tailBranch103614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch103735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) (Tr.node (17179869184, 29449806443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29844177219) (Tr.node (17179869184, 29469641189) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) (Tr.node (17179869184,
    29452649255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519994084) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) (Tr.node (17179869184, 29490717055)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103736 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103735 tailBranch100151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103737 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101944 tailBranch103736

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch103738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch102841 tailBranch103737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch103739 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch103738 tailBranch103290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch103740 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch103739 tailBranch103515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103740 tailBranch103628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch103749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) (Tr.node (17179869184, 29449805568) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29843437813) (Tr.node (17179869184, 29469567396) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) (Tr.node (17179869184,
    29452587334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519921826) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) (Tr.node (17179869184, 29490692651)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103749 tailBranch100165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103751 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101958 tailBranch103750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch103752 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch102855 tailBranch103751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch103753 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch103752 tailBranch103304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch103754 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch103753 tailBranch103529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch103755 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch103754 tailBranch103642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch103763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) (Tr.node (17179869184, 29449804694) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29842698664) (Tr.node (17179869184, 29469493613) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) (Tr.node (17179869184,
    29452525421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519849581) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) (Tr.node (17179869184, 29490668251)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103763 tailBranch100179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101972 tailBranch103764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch103766 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch102869 tailBranch103765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch103767 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch103766 tailBranch103318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch103768 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch103767 tailBranch103543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch103769 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch103768 tailBranch103656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103769 tailBranch103713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch103777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) (Tr.node (17179869184, 29449804336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29841872338) (Tr.node (17179869184, 29469426787) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) (Tr.node (17179869184,
    29452469241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519787217) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) (Tr.node (17179869184, 29490639050)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103777 tailBranch100193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch101986 tailBranch103778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch103780 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch102883 tailBranch103779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch103781 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch103780 tailBranch103332

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch103782 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch103781 tailBranch103557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch103783 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch103782 tailBranch103670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch103784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch103783 tailBranch103727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch103791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) (Tr.node (17179869184, 29449804268) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29841133673) (Tr.node (17179869184, 29469353026) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) (Tr.node (17179869184,
    29452418512) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519715001) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) (Tr.node (17179869184, 29490609853)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103791 tailBranch100207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch102000 tailBranch103792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch103794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch102897 tailBranch103793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch103795 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch103794 tailBranch103346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch103796 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch103795 tailBranch103571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch103797 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch103796 tailBranch103684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch103798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch103797 tailBranch103741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch103799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch103798 tailBranch103770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch103805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) (Tr.node (17179869184, 29449804262) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29840307953) (Tr.node (17179869184, 29469279276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) (Tr.node (17179869184,
    29452372956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519642798) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) (Tr.node (17179869184, 29490585463)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103806 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103805 tailBranch100221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch103807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch102014 tailBranch103806

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103807 tailBranch102911

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103360 tailBranch103808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103585 tailBranch103809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103698 tailBranch103810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103755 tailBranch103811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103784 tailBranch103812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch103814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch103799 tailBranch103813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch103819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) (Tr.node (17179869184, 29449804256) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29839482519) (Tr.node (17179869184, 29469205537) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) (Tr.node (17179869184,
    29452327405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519570608) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) (Tr.node (17179869184, 29490561076)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch103833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) (Tr.node (17179869184, 29449804251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29838744564) (Tr.node (17179869184, 29469124527) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) (Tr.node (17179869184,
    29452286747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519508284) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) (Tr.node (17179869184, 29490531895)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch103847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) (Tr.node (17179869184, 29449804079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29837919735) (Tr.node (17179869184, 29469035908) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) (Tr.node (17179869184,
    29452241210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519455098) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) (Tr.node (17179869184, 29490497490)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch103861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) (Tr.node (17179869184, 29449803516) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29837095191) (Tr.node (17179869184, 29468954921) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) (Tr.node (17179869184,
    29452200562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519410323) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) (Tr.node (17179869184, 29490468316)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch103875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) (Tr.node (17179869184, 29449802952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29836270933) (Tr.node (17179869184, 29468873946) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) (Tr.node (17179869184,
    29452159919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519365555) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) (Tr.node (17179869184, 29490439148)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch103889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) (Tr.node (17179869184, 29449801770) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29835533913) (Tr.node (17179869184, 29468785367) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) (Tr.node (17179869184,
    29452114402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519320796) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) (Tr.node (17179869184, 29490404760)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch103903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) (Tr.node (17179869184, 29449799742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29834879197) (Tr.node (17179869184, 29468704413) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) (Tr.node (17179869184,
    29452073769) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519283717) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) (Tr.node (17179869184, 29490364727)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch103917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) (Tr.node (17179869184, 29449798559) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29834142717) (Tr.node (17179869184, 29468615861) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) (Tr.node (17179869184,
    29452028264) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519238976) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) (Tr.node (17179869184, 29490324700)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch103931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) (Tr.node (17179869184, 29449797377) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29833406491) (Tr.node (17179869184, 29468527322) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) (Tr.node (17179869184,
    29451982766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519194243) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) (Tr.node (17179869184, 29490284679)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch103945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) (Tr.node (17179869184, 29449796814) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29832670521) (Tr.node (17179869184, 29468430848) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) (Tr.node (17179869184,
    29451937273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519157181) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) (Tr.node (17179869184, 29490238589)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch103959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) (Tr.node (17179869184, 29449796251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29831934805) (Tr.node (17179869184, 29468326101) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) (Tr.node (17179869184,
    29451896660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519120125) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) (Tr.node (17179869184, 29490198579)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch103973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) (Tr.node (17179869184, 29449796079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29831199343) (Tr.node (17179869184, 29468212743) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) (Tr.node (17179869184,
    29451860650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519090015) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) (Tr.node (17179869184, 29490158576)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch103987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) (Tr.node (17179869184, 29449795908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29830464136) (Tr.node (17179869184, 29468099402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) (Tr.node (17179869184,
    29451824644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519059910) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) (Tr.node (17179869184, 29490118579)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch104001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) (Tr.node (17179869184, 29449795345) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29829810840) (Tr.node (17179869184, 29467994698) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) (Tr.node (17179869184,
    29451784049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519036026) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) (Tr.node (17179869184, 29490072520)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch104015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) (Tr.node (17179869184, 29449794164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29829234566) (Tr.node (17179869184, 29467898286) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) (Tr.node (17179869184,
    29451743460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519012146) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) (Tr.node (17179869184, 29490019974)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch104029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) (Tr.node (17179869184, 29449793601) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29828581748) (Tr.node (17179869184, 29467793612) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) (Tr.node (17179869184,
    29451707467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518982060) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) (Tr.node (17179869184, 29489960516)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch104043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) (Tr.node (17179869184, 29449793038) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29827929155) (Tr.node (17179869184, 29467688954) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) (Tr.node (17179869184,
    29451671480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518951979) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) (Tr.node (17179869184, 29489901067)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch104057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) (Tr.node (17179869184, 29449792867) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29827195361) (Tr.node (17179869184, 29467584311) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) (Tr.node (17179869184,
    29451639811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518928110) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) (Tr.node (17179869184, 29489834284)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch104071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) (Tr.node (17179869184, 29449792861) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29826461821) (Tr.node (17179869184, 29467471074) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) (Tr.node (17179869184,
    29451608146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518898042) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) (Tr.node (17179869184, 29489759742)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch104085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) (Tr.node (17179869184, 29449792855) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29825809849) (Tr.node (17179869184, 29467366460) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) (Tr.node (17179869184,
    29451580523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518861063) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) (Tr.node (17179869184, 29489692978)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch104099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) (Tr.node (17179869184, 29449792849) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29825158102) (Tr.node (17179869184, 29467261860) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) (Tr.node (17179869184,
    29451552903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518824090) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) (Tr.node (17179869184, 29489626225)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch104113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) (Tr.node (17179869184, 29449792677) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29824583013) (Tr.node (17179869184, 29467148674) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) (Tr.node (17179869184,
    29451521252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518779497) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) (Tr.node (17179869184, 29489566817)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch104127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) (Tr.node (17179869184, 29449792115) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29824079742) (Tr.node (17179869184, 29467044103) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526970341) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30553276197) (Tr.node (17179869184, 29653667176) (Tr.node (17179869184,
    29451493639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518726575) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) (Tr.node (17179869184, 29489514323)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch104141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) (Tr.node (17179869184, 29449790938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29823505075) (Tr.node (17179869184, 29466947804) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526891704) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30551518082) (Tr.node (17179869184, 29653229199) (Tr.node (17179869184,
    29451469786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518673661) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) (Tr.node (17179869184, 29489468315)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch104155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) (Tr.node (17179869184, 29449789760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29822930606) (Tr.node (17179869184, 29466851518) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526813082) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30549761251) (Tr.node (17179869184, 29652791350) (Tr.node (17179869184,
    29451445937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518620758) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) (Tr.node (17179869184, 29489422314)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch104169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) (Tr.node (17179869184, 29449788582) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29822280116) (Tr.node (17179869184, 29466746994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526746270) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30548005703) (Tr.node (17179869184, 29652402709) (Tr.node (17179869184,
    29451418336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518558822) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) (Tr.node (17179869184, 29489376320)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch104183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) (Tr.node (17179869184, 29449786564) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29821706017) (Tr.node (17179869184, 29466642485) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526667683) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30546627289) (Tr.node (17179869184, 29651965131) (Tr.node (17179869184,
    29451390739) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518505936) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) (Tr.node (17179869184, 29489336379)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch104197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) (Tr.node (17179869184, 29449783481) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29821132116) (Tr.node (17179869184, 29466546238) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526576371) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30544874592) (Tr.node (17179869184, 29651475747) (Tr.node (17179869184,
    29451363145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518461383) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) (Tr.node (17179869184, 29489290400)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch104211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) (Tr.node (17179869184, 29449780398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29820558412) (Tr.node (17179869184, 29466450005) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526485077) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30543123171) (Tr.node (17179869184, 29650986506) (Tr.node (17179869184,
    29451335555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518416839) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) (Tr.node (17179869184, 29489244428)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch104225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) (Tr.node (17179869184, 29449778380) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29819908897) (Tr.node (17179869184, 29466345543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526406532) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30541747255) (Tr.node (17179869184, 29650442626) (Tr.node (17179869184,
    29451311720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518363986) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) (Tr.node (17179869184, 29489204503)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch104239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) (Tr.node (17179869184, 29449775298) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29819335562) (Tr.node (17179869184, 29466232518) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526339774) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30540701143) (Tr.node (17179869184, 29649953655) (Tr.node (17179869184,
    29451284137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518319456) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) (Tr.node (17179869184, 29489158547)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch104253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) (Tr.node (17179869184, 29449770927) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29818833608) (Tr.node (17179869184, 29466119509) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526273029) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30539655792) (Tr.node (17179869184, 29649516642) (Tr.node (17179869184,
    29451252535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518282535) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) (Tr.node (17179869184, 29489106136)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch104267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) (Tr.node (17179869184, 29449766556) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29818331828) (Tr.node (17179869184, 29466006516) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526206297) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30538611201) (Tr.node (17179869184, 29649079758) (Tr.node (17179869184,
    29451220938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518245621) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) (Tr.node (17179869184, 29489053734)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch104281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) (Tr.node (17179869184, 29449760673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29817896596) (Tr.node (17179869184, 29465902111) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526139578) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30537567368) (Tr.node (17179869184, 29648643000) (Tr.node (17179869184,
    29451193365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518201119) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) (Tr.node (17179869184, 29489007796)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch104295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) (Tr.node (17179869184, 29449753053) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29817395183) (Tr.node (17179869184, 29465789151) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526083671) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30536806652) (Tr.node (17179869184, 29648255200) (Tr.node (17179869184,
    29451161776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518148323) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) (Tr.node (17179869184, 29488961866)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch104309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) (Tr.node (17179869184, 29449743472) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29816822957) (Tr.node (17179869184, 29465676208) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526016982) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30535764553) (Tr.node (17179869184, 29647818712) (Tr.node (17179869184,
    29451134211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518095537) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) (Tr.node (17179869184, 29488921972)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch104323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) (Tr.node (17179869184, 29449733893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29816250927) (Tr.node (17179869184, 29465563281) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525950307) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30534723209) (Tr.node (17179869184, 29647382351) (Tr.node (17179869184,
    29451106649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518042760) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) (Tr.node (17179869184, 29488882084)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch104337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) (Tr.node (17179869184, 29449724315) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29815603515) (Tr.node (17179869184, 29465441471) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525894429) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30533963769) (Tr.node (17179869184, 29646946118) (Tr.node (17179869184,
    29451079091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517998286) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) (Tr.node (17179869184, 29488836177)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch104351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) (Tr.node (17179869184, 29449712554) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29815031852) (Tr.node (17179869184, 29465328575) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525848393) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30532924150) (Tr.node (17179869184, 29646510012) (Tr.node (17179869184,
    29451055279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517945531) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) (Tr.node (17179869184, 29488796300)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch104365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) (Tr.node (17179869184, 29449702978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29814384910) (Tr.node (17179869184, 29465206801) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525811243) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30531560952) (Tr.node (17179869184, 29646022463) (Tr.node (17179869184,
    29451034939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517901072) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) (Tr.node (17179869184, 29488762028)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch104379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) (Tr.node (17179869184, 29449693404) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29813738189) (Tr.node (17179869184, 29465085045) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525774100) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30530198738) (Tr.node (17179869184, 29645535056) (Tr.node (17179869184,
    29451014602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517856620) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) (Tr.node (17179869184, 29488727760)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch104393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) (Tr.node (17179869184, 29449685789) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29813167063) (Tr.node (17179869184, 29464972194) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525744884) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30528470277) (Tr.node (17179869184, 29645099302) (Tr.node (17179869184,
    29450997462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517812177) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) (Tr.node (17179869184, 29488698670)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch104407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) (Tr.node (17179869184, 29449676217) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29812520811) (Tr.node (17179869184, 29464859360) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525707758) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30526743062) (Tr.node (17179869184, 29644712281) (Tr.node (17179869184,
    29450977130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517759465) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) (Tr.node (17179869184, 29488674332)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch104421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) (Tr.node (17179869184, 29449668604) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29811950051) (Tr.node (17179869184, 29464737658) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525661777) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30524607275) (Tr.node (17179869184, 29644371078) (Tr.node (17179869184,
    29450953337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517715037) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) (Tr.node (17179869184, 29488649997)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch104435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) (Tr.node (17179869184, 29449660991) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29811379486) (Tr.node (17179869184, 29464615974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525615806) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30522473026) (Tr.node (17179869184, 29644029974) (Tr.node (17179869184,
    29450929546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517670617) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) (Tr.node (17179869184, 29488625666)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch104449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) (Tr.node (17179869184, 29449651423) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29810809116) (Tr.node (17179869184, 29464485092) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525578699) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30519888217) (Tr.node (17179869184, 29643643318) (Tr.node (17179869184,
    29450905759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517617936) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) (Tr.node (17179869184, 29488605660)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch104463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) (Tr.node (17179869184, 29449641856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29810309409) (Tr.node (17179869184, 29464363441) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525549504) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30517756728) (Tr.node (17179869184, 29643256774) (Tr.node (17179869184,
    29450878241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517573531) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) (Tr.node (17179869184, 29488581337)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch104477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) (Tr.node (17179869184, 29449630112) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29809739453) (Tr.node (17179869184, 29464250680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525520314) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30515175975) (Tr.node (17179869184, 29642821882) (Tr.node (17179869184,
    29450854459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517536691) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) (Tr.node (17179869184, 29488561336)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch104491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) (Tr.node (17179869184, 29449618369) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29809169693) (Tr.node (17179869184, 29464137936) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525491131) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30512597074) (Tr.node (17179869184, 29642387116) (Tr.node (17179869184,
    29450830681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517499858) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) (Tr.node (17179869184, 29488541339)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch104505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) (Tr.node (17179869184, 29449604226) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29808670450) (Tr.node (17179869184, 29464025208) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525461953) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30509527437) (Tr.node (17179869184, 29642000882) (Tr.node (17179869184,
    29450810365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517455480) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) (Tr.node (17179869184, 29488517029)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553194978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch104519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) (Tr.node (17179869184, 29449590085) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29808101103) (Tr.node (17179869184, 29463903630) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525439729) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30506951898) (Tr.node (17179869184, 29641566383) (Tr.node (17179869184,
    29450786594) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517411110) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) (Tr.node (17179869184, 29488497036)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553133527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch104533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) (Tr.node (17179869184, 29449573322) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29807602178) (Tr.node (17179869184, 29463772871) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525410565) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30504378204) (Tr.node (17179869184, 29641080809) (Tr.node (17179869184,
    29450766283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517366748) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) (Tr.node (17179869184, 29488480939)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553084104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch104547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) (Tr.node (17179869184, 29449556562) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29807103424) (Tr.node (17179869184, 29463642130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525381407) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30501806354) (Tr.node (17179869184, 29640595376) (Tr.node (17179869184,
    29450745976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517322394) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) (Tr.node (17179869184, 29488464844)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553034692) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch104561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) (Tr.node (17179869184, 29449542425) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29806670357) (Tr.node (17179869184, 29463511407) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525344372) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30498746603) (Tr.node (17179869184, 29640161227) (Tr.node (17179869184,
    29450728855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517269804) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) (Tr.node (17179869184, 29488448752)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552995991) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch104575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) (Tr.node (17179869184, 29449525669) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29806237437) (Tr.node (17179869184, 29463389894) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525315224) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30496178095) (Tr.node (17179869184, 29639676091) (Tr.node (17179869184,
    29450711737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517225465) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) (Tr.node (17179869184, 29488436130)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552966689) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch104589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) (Tr.node (17179869184, 29449508915) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805865488) (Tr.node (17179869184, 29463277253) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525293016) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30494057263) (Tr.node (17179869184, 29639191095) (Tr.node (17179869184,
    29450691438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517188669) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) (Tr.node (17179869184, 29488420043)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552945478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch104603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) (Tr.node (17179869184, 29449492164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805493666) (Tr.node (17179869184, 29463164627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525270813) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30491937945) (Tr.node (17179869184, 29638706241) (Tr.node (17179869184,
    29450671141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517151881) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) (Tr.node (17179869184, 29488403958)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552924272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch104617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) (Tr.node (17179869184, 29449472572) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805061231) (Tr.node (17179869184, 29463060531) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525241685) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30489375601) (Tr.node (17179869184, 29638272552) (Tr.node (17179869184,
    29450654029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517107569) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) (Tr.node (17179869184, 29488383992)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552903070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch104631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) (Tr.node (17179869184, 29449449919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29804563656) (Tr.node (17179869184, 29462964627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525212563) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30486328936) (Tr.node (17179869184, 29637838988) (Tr.node (17179869184,
    29450636919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517055036) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) (Tr.node (17179869184, 29488359726)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552888647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch104645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) (Tr.node (17179869184, 29449430332) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29803996421) (Tr.node (17179869184, 29462876577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525190370) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30482756833) (Tr.node (17179869184, 29637453683) (Tr.node (17179869184,
    29450622720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517002513) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) (Tr.node (17179869184, 29488339765)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552874227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch104659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) (Tr.node (17179869184, 29449410748) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29803429379) (Tr.node (17179869184, 29462788539) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525168182) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30479187272) (Tr.node (17179869184, 29637068490) (Tr.node (17179869184,
    29450608522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516950000) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) (Tr.node (17179869184, 29488319807)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552859810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch104673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) (Tr.node (17179869184, 29449388104) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802932266) (Tr.node (17179869184, 29462708016) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525139080) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30475052154) (Tr.node (17179869184, 29636635332) (Tr.node (17179869184,
    29450596963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516905716) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) (Tr.node (17179869184, 29488299852)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552845396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch104687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) (Tr.node (17179869184, 29449368524) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802500438) (Tr.node (17179869184, 29462627504) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525116900) .nil .nil) .nil))) (Tr.node (1, 0)
    (Tr.node (17179869184, 30471487280) (Tr.node (17179869184, 29636250348) (Tr.node (17179869184,
    29450585406) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516853223) .nil .nil)
    .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) (Tr.node (17179869184, 29488275603)
    .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552836449) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
