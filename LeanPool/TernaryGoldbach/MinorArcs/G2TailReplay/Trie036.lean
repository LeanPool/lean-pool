/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie032
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie033
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie034
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie035
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch124000 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch120159 tailBranch123999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615931680) (Tr.node (17179869184, 29762853189) (Tr.node
    (17179869184, 29456872280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524481532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407360070) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30089873735) (Tr.node (17179869184, 29501704232) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566763347) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439408496) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116333 tailBranch124013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch124015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch120174 tailBranch124014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615530365) (Tr.node (17179869184, 29762499759) (Tr.node
    (17179869184, 29456867214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524480078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359884) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30089316710) (Tr.node (17179869184, 29501679940) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566666630) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439364668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116348 tailBranch124028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch124030 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch120189 tailBranch124029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615334664) (Tr.node (17179869184, 29762194394) (Tr.node
    (17179869184, 29456860265) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524478624) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359856) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30088865276) (Tr.node (17179869184, 29501660187) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566551995) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439324942) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116363 tailBranch124043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch124045 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch120204 tailBranch124044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124058 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30615139130) (Tr.node (17179869184, 29761841199) (Tr.node
    (17179869184, 29456851134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524475250) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359846) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30088308810) (Tr.node (17179869184, 29501644501) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566455320) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439289113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116378 tailBranch124058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch124060 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch120219 tailBranch124059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30614739254) (Tr.node (17179869184, 29761536010) (Tr.node
    (17179869184, 29456839525) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524469160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359819) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30087636448) (Tr.node (17179869184, 29501628818) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566340743) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439249397) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116393 tailBranch124073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch124075 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch120234 tailBranch124074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30614339719) (Tr.node (17179869184, 29761230915) (Tr.node
    (17179869184, 29456827918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524463070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359792) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30086964391) (Tr.node (17179869184, 29501613137) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566226193) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439209685) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116408 tailBranch124088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch124090 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch120249 tailBranch124089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30613664552) (Tr.node (17179869184, 29760970269) (Tr.node
    (17179869184, 29456816312) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524453472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30086292641) (Tr.node (17179869184, 29501593398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29566092241) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439165886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116423 tailBranch124103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch124105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch120264 tailBranch124104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124118 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30613265493) (Tr.node (17179869184, 29760709703) (Tr.node
    (17179869184, 29456801934) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524439570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407359120) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30085737036) (Tr.node (17179869184, 29501569136) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565937378) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439126183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116438 tailBranch124118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch124120 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch120279 tailBranch124119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612866774) (Tr.node (17179869184, 29760404921) (Tr.node
    (17179869184, 29456784488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524429974) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358934) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30085065952) (Tr.node (17179869184, 29501549403) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565803483) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439086485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116453 tailBranch124133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch124135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch120294 tailBranch124134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612468394) (Tr.node (17179869184, 29760100234) (Tr.node
    (17179869184, 29456767044) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524420380) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358748) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30084395172) (Tr.node (17179869184, 29501529673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565669620) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439046792) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116468 tailBranch124148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch124150 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch120309 tailBranch124149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30612273025) (Tr.node (17179869184, 29759795641) (Tr.node
    (17179869184, 29456752671) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524414293) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358563) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30083598254) (Tr.node (17179869184, 29501514002) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565555183) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29439003016) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116483 tailBranch124163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch124165 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch120324 tailBranch124164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611875523) (Tr.node (17179869184, 29759443460) (Tr.node
    (17179869184, 29456741071) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524408208) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358536) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30082928029) (Tr.node (17179869184, 29501494279) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565440773) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438954958) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116498 tailBranch124178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch124180 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch120339 tailBranch124179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611478358) (Tr.node (17179869184, 29759040269) (Tr.node
    (17179869184, 29456726703) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524402124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358525) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30082373435) (Tr.node (17179869184, 29501470040) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565307014) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438902420) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116513 tailBranch124193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch124195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch120354 tailBranch124194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124208 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30611081529) (Tr.node (17179869184, 29758637204) (Tr.node
    (17179869184, 29456712336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524396041) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358515) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30081819093) (Tr.node (17179869184, 29501445805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565173286) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438849888) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116528 tailBranch124208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633042400)`. -/
def tailBranch124210 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633042400) tailBranch120369 tailBranch124209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124210 tailBranch122290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30610413030) (Tr.node (17179869184, 29758285319) (Tr.node
    (17179869184, 29456697972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524386459) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407358381) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30081265003) (Tr.node (17179869184, 29501416592) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29565018719) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438797362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116543 tailBranch124223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40633023417)`. -/
def tailBranch124225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40633023417) tailBranch120384 tailBranch124224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124226 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124225 tailBranch122305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30609403053) (Tr.node (17179869184, 29757882519) (Tr.node
    (17179869184, 29456683609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524372588) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407357980) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30080596156) (Tr.node (17179869184, 29501381939) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564841814) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438744843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116558 tailBranch124238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40617240155)`. -/
def tailBranch124240 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40617240155) tailBranch120399 tailBranch124239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124241 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124240 tailBranch122320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30608393929) (Tr.node (17179869184, 29757479844) (Tr.node
    (17179869184, 29456666185) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524363009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407357580) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30080042518) (Tr.node (17179869184, 29501341384) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564641077) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438687648) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124254 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116573 tailBranch124253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40557026794)`. -/
def tailBranch124255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40557026794) tailBranch120414 tailBranch124254

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124256 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124255 tailBranch122335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124268 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30607385658) (Tr.node (17179869184, 29757077294) (Tr.node
    (17179869184, 29456648763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524353432) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407357180) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30079489130) (Tr.node (17179869184, 29501300834) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564440387) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438630460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116588 tailBranch124268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40497188596)`. -/
def tailBranch124270 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40497188596) tailBranch120429 tailBranch124269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124271 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124270 tailBranch122350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30605967904) (Tr.node (17179869184, 29756620493) (Tr.node
    (17179869184, 29456634405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524347351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407356373) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30078935993) (Tr.node (17179869184, 29501253923) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564239744) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438577959) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124284 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116603 tailBranch124283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40366305594)`. -/
def tailBranch124285 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40366305594) tailBranch120444 tailBranch124284

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124286 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124285 tailBranch122365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30604961016) (Tr.node (17179869184, 29756163833) (Tr.node
    (17179869184, 29456622815) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524343976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407355566) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30078268520) (Tr.node (17179869184, 29501200188) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29564062989) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438520785) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116618 tailBranch124298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40236228031)`. -/
def tailBranch124300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40236228031) tailBranch120459 tailBranch124299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124301 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124300 tailBranch122380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30603546024) (Tr.node (17179869184, 29755649568) (Tr.node
    (17179869184, 29456613695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524340602) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407355166) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30077715834) (Tr.node (17179869184, 29501139168) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563862446) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438468295) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116633 tailBranch124313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40176788700)`. -/
def tailBranch124315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40176788700) tailBranch120474 tailBranch124314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124315 tailBranch122395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30602132222) (Tr.node (17179869184, 29755135461) (Tr.node
    (17179869184, 29456604577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524337228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407354766) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30077163397) (Tr.node (17179869184, 29501078158) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563661950) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438415812) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116648 tailBranch124328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40117710704)`. -/
def tailBranch124330 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40117710704) tailBranch120489 tailBranch124329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124330 tailBranch122410

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30601127245) (Tr.node (17179869184, 29754679190) (Tr.node
    (17179869184, 29456597633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524335767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353960) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30076714744) (Tr.node (17179869184, 29501017158) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563436189) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438358660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116663 tailBranch124343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40101156232)`. -/
def tailBranch124345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40101156232) tailBranch120504 tailBranch124344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124345 tailBranch122425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30600460980) (Tr.node (17179869184, 29754165420) (Tr.node
    (17179869184, 29456592566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524335430) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353560) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30076266294) (Tr.node (17179869184, 29500948418) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563235781) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438296642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116678 tailBranch124358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40043117265)`. -/
def tailBranch124360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40043117265) tailBranch120519 tailBranch124359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124361 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124360 tailBranch122440

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30600063667) (Tr.node (17179869184, 29753590777) (Tr.node
    (17179869184, 29456587500) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524333970) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353425) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30075714704) (Tr.node (17179869184, 29500871479) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29563035421) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438229559) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116693 tailBranch124373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40026588004)`. -/
def tailBranch124375 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40026588004) tailBranch120534 tailBranch124374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124375 tailBranch122455

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30599666687) (Tr.node (17179869184, 29753016311) (Tr.node
    (17179869184, 29456582434) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524332510) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353291) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30075163362) (Tr.node (17179869184, 29500794552) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562835107) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438162485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116708 tailBranch124388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40010156840)`. -/
def tailBranch124390 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40010156840) tailBranch120549 tailBranch124389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124390 tailBranch122470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30599002604) (Tr.node (17179869184, 29752377647) (Tr.node
    (17179869184, 29456578950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524332173) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30074498428) (Tr.node (17179869184, 29500725842) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562658605) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438095419) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116723 tailBranch124403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993822616)`. -/
def tailBranch124405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993822616) tailBranch120564 tailBranch124404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124405 tailBranch122485

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30598003698) (Tr.node (17179869184, 29751671427) (Tr.node
    (17179869184, 29456576751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353270) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30073709385) (Tr.node (17179869184, 29500664883) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562482144) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29438033428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116738 tailBranch124418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993471332)`. -/
def tailBranch124420 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993471332) tailBranch120579 tailBranch124419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124420 tailBranch122500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30597340474) (Tr.node (17179869184, 29751033137) (Tr.node
    (17179869184, 29456573268) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353260) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30072785746) (Tr.node (17179869184, 29500596196) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562327967) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437976313) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116753 tailBranch124433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39993122096)`. -/
def tailBranch124435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39993122096) tailBranch120594 tailBranch124434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124436 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124435 tailBranch122515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30596677804) (Tr.node (17179869184, 29750395043) (Tr.node
    (17179869184, 29456569786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353249) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30071862524) (Tr.node (17179869184, 29500527520) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562173827) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437919204) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116768 tailBranch124448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39992774885)`. -/
def tailBranch124450 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39992774885) tailBranch120609 tailBranch124449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124450 tailBranch122530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30596015688) (Tr.node (17179869184, 29749821366) (Tr.node
    (17179869184, 29456564725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524331494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353223) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30071074430) (Tr.node (17179869184, 29500450660) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29562040448) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437866768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116783 tailBranch124463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39985154378)`. -/
def tailBranch124465 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39985154378) tailBranch120624 tailBranch124464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124466 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124465 tailBranch122545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595619531) (Tr.node (17179869184, 29749308642) (Tr.node
    (17179869184, 29456557792) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524330038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353039) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30070410670) (Tr.node (17179869184, 29500373813) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561926322) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437818805) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116798 tailBranch124478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39948286605)`. -/
def tailBranch124480 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39948286605) tailBranch120639 tailBranch124479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124480 tailBranch122560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595421131) (Tr.node (17179869184, 29748735338) (Tr.node
    (17179869184, 29456548695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407353012) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30069747209) (Tr.node (17179869184, 29500305167) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561793011) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437766383) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116813 tailBranch124493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39911628905)`. -/
def tailBranch124495 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39911628905) tailBranch120654 tailBranch124494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124496 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124495 tailBranch122575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124508 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30595222896) (Tr.node (17179869184, 29748162210) (Tr.node
    (17179869184, 29456539599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329364) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352985) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30069084046) (Tr.node (17179869184, 29500236532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561659731) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437713967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116828 tailBranch124508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39875178899)`. -/
def tailBranch124510 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39875178899) tailBranch120669 tailBranch124509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124511 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124510 tailBranch122590

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594828113) (Tr.node (17179869184, 29747589258) (Tr.node
    (17179869184, 29456532668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524329362) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352975) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30068421181) (Tr.node (17179869184, 29500167908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561505796) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437666020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116843 tailBranch124523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867422529)`. -/
def tailBranch124525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867422529) tailBranch120684 tailBranch124524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124525 tailBranch122605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594630072) (Tr.node (17179869184, 29747016483) (Tr.node
    (17179869184, 29456523575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328912) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352948) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30067635089) (Tr.node (17179869184, 29500091113) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561372574) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437618079) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116858 tailBranch124538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39867236843)`. -/
def tailBranch124540 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39867236843) tailBranch120699 tailBranch124539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124540 tailBranch122620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594561417) (Tr.node (17179869184, 29746504475) (Tr.node
    (17179869184, 29456516646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352765) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30066715394) (Tr.node (17179869184, 29500005691) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561239383) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437565683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116873 tailBranch124553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39859665570)`. -/
def tailBranch124555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39859665570) tailBranch120714 tailBranch124554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124555 tailBranch122635

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594492818) (Tr.node (17179869184, 29745992625) (Tr.node
    (17179869184, 29456509719) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352581) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30065796113) (Tr.node (17179869184, 29499920283) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29561106223) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437513293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116888 tailBranch124568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39852136244)`. -/
def tailBranch124570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39852136244) tailBranch120729 tailBranch124569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124570 tailBranch122650

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594486506) (Tr.node (17179869184, 29745538067) (Tr.node
    (17179869184, 29456504661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328906) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352554) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30064733015) (Tr.node (17179869184, 29499834888) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560952447) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437456251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116903 tailBranch124583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39817736109)`. -/
def tailBranch124585 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39817736109) tailBranch120744 tailBranch124584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124585 tailBranch122665

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594480199) (Tr.node (17179869184, 29745026549) (Tr.node
    (17179869184, 29456499604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524328456) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352544) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30063814495) (Tr.node (17179869184, 29499758138) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560819344) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437403873) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116918 tailBranch124598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39737595750)`. -/
def tailBranch124600 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39737595750) tailBranch120759 tailBranch124599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124600 tailBranch122680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594469689) (Tr.node (17179869184, 29744454749) (Tr.node
    (17179869184, 29456496123) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524326779) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352410) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30062752417) (Tr.node (17179869184, 29499681400) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560705415) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437351501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116933 tailBranch124613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39703372985)`. -/
def tailBranch124615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39703372985) tailBranch120774 tailBranch124614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124615 tailBranch122695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594459188) (Tr.node (17179869184, 29743883125) (Tr.node
    (17179869184, 29456492642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524325102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407352276) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30061690815) (Tr.node (17179869184, 29499604674) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560591512) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437299136) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116948 tailBranch124628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39669335710)`. -/
def tailBranch124630 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39669335710) tailBranch120789 tailBranch124629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124630 tailBranch122710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594452944) (Tr.node (17179869184, 29743372042) (Tr.node
    (17179869184, 29456489161) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524324653) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407351879) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30060773405) (Tr.node (17179869184, 29499519337) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560495276) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437251231) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116963 tailBranch124643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39661549026)`. -/
def tailBranch124645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39661549026) tailBranch120804 tailBranch124644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124646 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124645 tailBranch122725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594446705) (Tr.node (17179869184, 29742861116) (Tr.node
    (17179869184, 29456484108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524322977) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407351077) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30059712819) (Tr.node (17179869184, 29499442634) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560415212) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437207588) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116978 tailBranch124658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39628064923)`. -/
def tailBranch124660 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39628064923) tailBranch120819 tailBranch124659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124661 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124660 tailBranch122740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594436291) (Tr.node (17179869184, 29742407276) (Tr.node
    (17179869184, 29456477189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524319296) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407349732) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30058796168) (Tr.node (17179869184, 29499374102) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560319025) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437163950) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch116993 tailBranch124673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39620272119)`. -/
def tailBranch124675 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39620272119) tailBranch120834 tailBranch124674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124676 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124675 tailBranch122755

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594425886) (Tr.node (17179869184, 29741953575) (Tr.node
    (17179869184, 29456470272) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524315616) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407348387) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30057879927) (Tr.node (17179869184, 29499305580) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560222861) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437120317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117008 tailBranch124688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39612520656)`. -/
def tailBranch124690 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39612520656) tailBranch120849 tailBranch124689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124691 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124690 tailBranch122770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594419709) (Tr.node (17179869184, 29741443155) (Tr.node
    (17179869184, 29456461198) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524309156) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407347043) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30057096897) (Tr.node (17179869184, 29499244765) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560142845) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437076690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117023 tailBranch124703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39604810097)`. -/
def tailBranch124705 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39604810097) tailBranch120864 tailBranch124704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124706 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124705 tailBranch122785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594409351) (Tr.node (17179869184, 29740989716) (Tr.node
    (17179869184, 29456454282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524302696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407346241) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30056436515) (Tr.node (17179869184, 29499191194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560077489) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29437028816) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117038 tailBranch124718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39572561351)`. -/
def tailBranch124720 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39572561351) tailBranch120879 tailBranch124719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124721 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch124720 tailBranch122800

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594399001) (Tr.node (17179869184, 29740479627) (Tr.node
    (17179869184, 29456449230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524299018) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407345844) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30055888244) (Tr.node (17179869184, 29499130400) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29560025305) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436976500) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117053 tailBranch124733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39499450992)`. -/
def tailBranch124735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39499450992) tailBranch120894 tailBranch124734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch124736 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch124735 tailBranch122815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594388660) (Tr.node (17179869184, 29739969694) (Tr.node
    (17179869184, 29456444180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524295340) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407345446) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30055340218) (Tr.node (17179869184, 29499069614) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559973132) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436924189) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117068 tailBranch124748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39426720428)`. -/
def tailBranch124750 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39426720428) tailBranch120909 tailBranch124749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch124751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch124750 tailBranch122830

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594382574) (Tr.node (17179869184, 29739399853) (Tr.node
    (17179869184, 29456437267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407345048) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30054792436) (Tr.node (17179869184, 29499001153) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559907829) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436867242) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117083 tailBranch124763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39297944429)`. -/
def tailBranch124765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39297944429) tailBranch120924 tailBranch124764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch124766 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch124765 tailBranch122845

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594372280) (Tr.node (17179869184, 29738890215) (Tr.node
    (17179869184, 29456430355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407344248) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30054346082) (Tr.node (17179869184, 29498940386) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559827928) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436814944) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117098 tailBranch124778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39225713605)`. -/
def tailBranch124780 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39225713605) tailBranch120939 tailBranch124779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch124781 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch124780 tailBranch122860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594293519) (Tr.node (17179869184, 29738380732) (Tr.node
    (17179869184, 29456421291) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293210) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407343850) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053990704) (Tr.node (17179869184, 29498886852) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559762651) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436767096) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117113 tailBranch124793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 39098580488)`. -/
def tailBranch124795 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 39098580488) tailBranch120954 tailBranch124794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch124796 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch124795 tailBranch122875

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594214823) (Tr.node (17179869184, 29737871406) (Tr.node
    (17179869184, 29456412228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524293207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407343453) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053635483) (Tr.node (17179869184, 29498833326) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559697390) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436719253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117128 tailBranch124808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38972094362)`. -/
def tailBranch124810 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38972094362) tailBranch120969 tailBranch124809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch124811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch124810 tailBranch122890

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594204495) (Tr.node (17179869184, 29737302319) (Tr.node
    (17179869184, 29456405319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524292879) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407342652) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30053189811) (Tr.node (17179869184, 29498786571) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559632144) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436675661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117143 tailBranch124823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38776825810)`. -/
def tailBranch124825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38776825810) tailBranch120984 tailBranch124824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch124826 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch124825 tailBranch122905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594198569) (Tr.node (17179869184, 29736670197) (Tr.node
    (17179869184, 29456400270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524291451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407341852) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30052643532) (Tr.node (17179869184, 29498746127) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559552328) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436636121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117158 tailBranch124838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38582540984)`. -/
def tailBranch124840 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38582540984) tailBranch120999 tailBranch124839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch124841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch124840 tailBranch122920

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594133397) (Tr.node (17179869184, 29736101439) (Tr.node
    (17179869184, 29456393363) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524290022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407340510) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30052198213) (Tr.node (17179869184, 29498699388) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559487109) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436592540) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117173 tailBranch124853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38306383649)`. -/
def tailBranch124855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38306383649) tailBranch121014 tailBranch124854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch124856 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch124855 tailBranch122935

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594068277) (Tr.node (17179869184, 29735532855) (Tr.node
    (17179869184, 29456386457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524288594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407339167) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30051753093) (Tr.node (17179869184, 29498652656) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559421905) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436548965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117188 tailBranch124868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 38031603663)`. -/
def tailBranch124870 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 38031603663) tailBranch121029 tailBranch124869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch124871 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch124870 tailBranch122950

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30594003211) (Tr.node (17179869184, 29734901353) (Tr.node
    (17179869184, 29456381410) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524285295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407337144) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30051207637) (Tr.node (17179869184, 29498605932) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559342153) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436509438) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117203 tailBranch124883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37839467127)`. -/
def tailBranch124885 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37839467127) tailBranch121044 tailBranch124884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch124886 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch124885 tailBranch122965

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593997237) (Tr.node (17179869184, 29734203672) (Tr.node
    (17179869184, 29456374506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283868) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407334300) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30050662423) (Tr.node (17179869184, 29498552463) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559246395) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436473761) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117218 tailBranch124898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37714633271)`. -/
def tailBranch124900 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37714633271) tailBranch121059 tailBranch124899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch124901 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch124900 tailBranch122980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593987194) (Tr.node (17179869184, 29733506204) (Tr.node
    (17179869184, 29456367603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407330497) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30050217811) (Tr.node (17179869184, 29498505753) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559166676) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436441738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117233 tailBranch124913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37642198939)`. -/
def tailBranch124915 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37642198939) tailBranch121074 tailBranch124914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch124916 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch124915 tailBranch122995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593977158) (Tr.node (17179869184, 29732808948) (Tr.node
    (17179869184, 29456360700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524283210) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407326694) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30049773396) (Tr.node (17179869184, 29498459049) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29559086976) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436409718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117248 tailBranch124928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37570118810)`. -/
def tailBranch124930 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37570118810) tailBranch121089 tailBranch124929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch124931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch124930 tailBranch123010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593971244) (Tr.node (17179869184, 29732042347) (Tr.node
    (17179869184, 29456351651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524282881) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407321793) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30049229002) (Tr.node (17179869184, 29498418643) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558991293) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436377702) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117263 tailBranch124943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37535624757)`. -/
def tailBranch124945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37535624757) tailBranch121104 tailBranch124944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch124946 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch124945 tailBranch123025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593961253) (Tr.node (17179869184, 29731345497) (Tr.node
    (17179869184, 29456344751) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524281455) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407315654) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30048684848) (Tr.node (17179869184, 29498378244) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558895632) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436342044) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117278 tailBranch124958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37524855622)`. -/
def tailBranch124960 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37524855622) tailBranch121119 tailBranch124959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch124961 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch124960 tailBranch123040

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593955371) (Tr.node (17179869184, 29730579385) (Tr.node
    (17179869184, 29456337851) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524278163) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407309517) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30048240941) (Tr.node (17179869184, 29498331565) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558815980) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436302549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117293 tailBranch124973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37514138387)`. -/
def tailBranch124975 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37514138387) tailBranch121134 tailBranch124974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch124976 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch124975 tailBranch123055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593949493) (Tr.node (17179869184, 29729813506) (Tr.node
    (17179869184, 29456330952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524274872) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407303380) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30047797230) (Tr.node (17179869184, 29498284893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558736347) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436263059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch124989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117308 tailBranch124988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37503472554)`. -/
def tailBranch124990 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37503472554) tailBranch121149 tailBranch124989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch124991 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch124990 tailBranch123070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593943620) (Tr.node (17179869184, 29728975175) (Tr.node
    (17179869184, 29456321909) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524271581) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407297244) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30047253893) (Tr.node (17179869184, 29498231492) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558671244) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436219538) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117323 tailBranch125003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37502930838)`. -/
def tailBranch125005 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37502930838) tailBranch121164 tailBranch125004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch125006 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch125005 tailBranch123085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593933748) (Tr.node (17179869184, 29728209741) (Tr.node
    (17179869184, 29456310433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524265657) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407289733) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30046600950) (Tr.node (17179869184, 29498178099) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558619203) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436171790) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117338 tailBranch125018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499798650)`. -/
def tailBranch125020 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499798650) tailBranch121179 tailBranch125019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch125021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch125020 tailBranch123100

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593927906) (Tr.node (17179869184, 29727444541) (Tr.node
    (17179869184, 29456296235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524256333) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407283598) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30045948297) (Tr.node (17179869184, 29498117530) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558578759) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436119623) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117353 tailBranch125033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37499279262)`. -/
def tailBranch125035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37499279262) tailBranch121194 tailBranch125034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch125036 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch125035 tailBranch123115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593922069) (Tr.node (17179869184, 29726679574) (Tr.node
    (17179869184, 29456282038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524247011) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407277464) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30045295932) (Tr.node (17179869184, 29498056970) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558538325) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436067461) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117368 tailBranch125048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37498762318)`. -/
def tailBranch125050 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37498762318) tailBranch121209 tailBranch125049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch125051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch125050 tailBranch123130

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593858719) (Tr.node (17179869184, 29725914839) (Tr.node
    (17179869184, 29456267844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524241089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407269955) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30044753417) (Tr.node (17179869184, 29497988785) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558508018) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29436015306) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117383 tailBranch125063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37495755268)`. -/
def tailBranch125065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37495755268) tailBranch121224 tailBranch125064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch125066 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch125065 tailBranch123145

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593852870) (Tr.node (17179869184, 29725219520) (Tr.node
    (17179869184, 29456250641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524231771) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407263822) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30044101680) (Tr.node (17179869184, 29497920611) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558467604) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435963157) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117398 tailBranch125078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37478414075)`. -/
def tailBranch125080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37478414075) tailBranch121239 tailBranch125079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch125081 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch125080 tailBranch123160

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593789692) (Tr.node (17179869184, 29724455272) (Tr.node
    (17179869184, 29456236451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524225851) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407256316) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30043330820) (Tr.node (17179869184, 29497844365) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558427200) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435906396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117413 tailBranch125093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37435224331)`. -/
def tailBranch125095 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37435224331) tailBranch121254 tailBranch125094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch125096 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch125095 tailBranch123175

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593726566) (Tr.node (17179869184, 29723691257) (Tr.node
    (17179869184, 29456222262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524219933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407248810) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30042560300) (Tr.node (17179869184, 29497768132) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558386805) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435849642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117428 tailBranch125108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37392234079)`. -/
def tailBranch125110 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37392234079) tailBranch121269 tailBranch125109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch125111 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch125110 tailBranch123190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593720688) (Tr.node (17179869184, 29722996531) (Tr.node
    (17179869184, 29456210794) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524214015) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407239793) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30041909325) (Tr.node (17179869184, 29497683380) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558356520) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435788083) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117443 tailBranch125123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37312568161)`. -/
def tailBranch125125 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37312568161) tailBranch121284 tailBranch125124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch125126 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch125125 tailBranch123205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593714815) (Tr.node (17179869184, 29722233001) (Tr.node
    (17179869184, 29456201757) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524210725) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407229126) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30041367731) (Tr.node (17179869184, 29497607169) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558316146) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435726531) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117458 tailBranch125138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37185493764)`. -/
def tailBranch125140 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37185493764) tailBranch121299 tailBranch125139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch125141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch125140 tailBranch123220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593705318) (Tr.node (17179869184, 29721397465) (Tr.node
    (17179869184, 29456190293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524204810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407220111) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040925381) (Tr.node (17179869184, 29497530970) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558285873) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435659982) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117473 tailBranch125153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 37000576351)`. -/
def tailBranch125155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 37000576351) tailBranch121314 tailBranch125154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch125156 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch125155 tailBranch123235

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593695829) (Tr.node (17179869184, 29720562182) (Tr.node
    (17179869184, 29456178831) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524198896) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407211096) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040483227) (Tr.node (17179869184, 29497454783) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558255606) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435593441) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117488 tailBranch125168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36816497568)`. -/
def tailBranch125170 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36816497568) tailBranch121329 tailBranch125169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch125171 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch125170 tailBranch123250

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125172 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125171 tailBranch124211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593690012) (Tr.node (17179869184, 29719651741) (Tr.node
    (17179869184, 29456167369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524192983) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407200433) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30040130131) (Tr.node (17179869184, 29497370090) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558233981) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435521709) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117503 tailBranch125183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36565069206)`. -/
def tailBranch125185 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36565069206) tailBranch121344 tailBranch125184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch125186 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch125185 tailBranch123265

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125187 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125186 tailBranch124226

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593627679) (Tr.node (17179869184, 29718741577) (Tr.node
    (17179869184, 29456158337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524183685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407189772) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039856023) (Tr.node (17179869184, 29497276442) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558203730) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435455183) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117518 tailBranch125198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36382363349)`. -/
def tailBranch125200 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36382363349) tailBranch121359 tailBranch125199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch125201 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch125200 tailBranch123280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125202 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch125201 tailBranch124241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593621851) (Tr.node (17179869184, 29717753113) (Tr.node
    (17179869184, 29456146879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524177774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407177324) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039503274) (Tr.node (17179869184, 29497173393) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558182113) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435388665) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117533 tailBranch125213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36256965421)`. -/
def tailBranch125215 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36256965421) tailBranch121374 tailBranch125214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch125216 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch125215 tailBranch123295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch125217 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch125216 tailBranch124256

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593616027) (Tr.node (17179869184, 29716764950) (Tr.node
    (17179869184, 29456135423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524171863) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407164877) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30039150681) (Tr.node (17179869184, 29497070361) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558160500) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435322154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117548 tailBranch125228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36132126061)`. -/
def tailBranch125230 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36132126061) tailBranch121389 tailBranch125229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch125231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch125230 tailBranch123310

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch125232 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch125231 tailBranch124271

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593553982) (Tr.node (17179869184, 29715855567) (Tr.node
    (17179869184, 29456126393) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524162572) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407152432) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038876870) (Tr.node (17179869184, 29496957485) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558146068) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435250459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117563 tailBranch125243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 36007840313)`. -/
def tailBranch125245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 36007840313) tailBranch121404 tailBranch125244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch125246 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch125245 tailBranch123325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch125247 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch125246 tailBranch124286

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593491986) (Tr.node (17179869184, 29715021647) (Tr.node
    (17179869184, 29456114940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524153282) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407141774) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038671836) (Tr.node (17179869184, 29496844626) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558137368) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435173385) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117578 tailBranch125258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35829168689)`. -/
def tailBranch125260 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35829168689) tailBranch121419 tailBranch125259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch125261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch125260 tailBranch123340

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch125262 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch125261 tailBranch124301

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593430040) (Tr.node (17179869184, 29714259880) (Tr.node
    (17179869184, 29456100778) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524147374) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407129332) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038466893) (Tr.node (17179869184, 29496741639) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558122943) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435101706) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117593 tailBranch125273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35705756599)`. -/
def tailBranch125275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35705756599) tailBranch121434 tailBranch125274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch125276 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch125275 tailBranch123355

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch125277 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch125276 tailBranch124316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593368144) (Tr.node (17179869184, 29713498344) (Tr.node
    (17179869184, 29456086617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524141467) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407116891) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038262040) (Tr.node (17179869184, 29496638669) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558108522) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29435030035) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117608 tailBranch125288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35582884607)`. -/
def tailBranch125290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35582884607) tailBranch121449 tailBranch125289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch125291 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch125290 tailBranch123370

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch125292 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch125291 tailBranch124331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593362259) (Tr.node (17179869184, 29712805614) (Tr.node
    (17179869184, 29456069460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524132184) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407106236) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30038057277) (Tr.node (17179869184, 29496525866) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558094104) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434963561) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117623 tailBranch125303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35504360313)`. -/
def tailBranch125305 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35504360313) tailBranch121464 tailBranch125304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch125306 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch125305 tailBranch123385

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch125307 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch125306 tailBranch124346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593353216) (Tr.node (17179869184, 29712178394) (Tr.node
    (17179869184, 29456052306) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524122903) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407097229) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037911166) (Tr.node (17179869184, 29496422926) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558085409) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434891908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117638 tailBranch125318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35460041032)`. -/
def tailBranch125320 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35460041032) tailBranch121479 tailBranch125319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch125321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch125320 tailBranch123400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch125322 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch125321 tailBranch124361

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593282128) (Tr.node (17179869184, 29711551365) (Tr.node
    (17179869184, 29456035154) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524116998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407086577) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037706610) (Tr.node (17179869184, 29496320003) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558071000) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434825449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117653 tailBranch125333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35440040791)`. -/
def tailBranch125335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35440040791) tailBranch121494 tailBranch125334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch125336 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch125335 tailBranch123415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch125337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch125336 tailBranch124376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593211097) (Tr.node (17179869184, 29710924525) (Tr.node
    (17179869184, 29456018005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524111095) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407075926) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037502144) (Tr.node (17179869184, 29496217095) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558056593) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434758998) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117668 tailBranch125348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35420126572)`. -/
def tailBranch125350 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35420126572) tailBranch121509 tailBranch125349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch125351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch125350 tailBranch123430

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch125352 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch125351 tailBranch124391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30593019629) (Tr.node (17179869184, 29710232694) (Tr.node
    (17179869184, 29455997576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524101820) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407066921) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037356179) (Tr.node (17179869184, 29496123590) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558042190) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434692555) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117683 tailBranch125363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35414789905)`. -/
def tailBranch125365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35414789905) tailBranch121524 tailBranch125364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch125366 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch125365 tailBranch123445

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch125367 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch125366 tailBranch124406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592948638) (Tr.node (17179869184, 29709472709) (Tr.node
    (17179869184, 29455973582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524088417) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407057917) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037258840) (Tr.node (17179869184, 29496020716) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558020648) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434631108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117698 tailBranch125378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35409475997)`. -/
def tailBranch125380 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35409475997) tailBranch121539 tailBranch125379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch125381 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch125380 tailBranch123460

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch125382 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch125381 tailBranch124421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592939502) (Tr.node (17179869184, 29708781276) (Tr.node
    (17179869184, 29455945737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524075016) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407050421) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30037113025) (Tr.node (17179869184, 29495908029) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29558006250) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434569668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117713 tailBranch125393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35389976171)`. -/
def tailBranch125395 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35389976171) tailBranch121554 tailBranch125394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch125396 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch125395 tailBranch123475

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch125397 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch125396 tailBranch124436

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592930373) (Tr.node (17179869184, 29708090053) (Tr.node
    (17179869184, 29455917896) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524061618) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407042926) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036967274) (Tr.node (17179869184, 29495795360) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557991855) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434508235) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117728 tailBranch125408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35370558798)`. -/
def tailBranch125410 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35370558798) tailBranch121569 tailBranch125409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch125411 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch125410 tailBranch123490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch125412 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch125411 tailBranch124451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592859695) (Tr.node (17179869184, 29707330799) (Tr.node
    (17179869184, 29455885921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524043340) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407033925) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036763394) (Tr.node (17179869184, 29495682709) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557983166) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434451598) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117743 tailBranch125423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35328489401)`. -/
def tailBranch125425 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35328489401) tailBranch121584 tailBranch125424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch125426 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch125425 tailBranch123505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch125427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch125426 tailBranch124466

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592669693) (Tr.node (17179869184, 29706639973) (Tr.node
    (17179869184, 29455853950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29524019428) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407023282) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036559603) (Tr.node (17179869184, 29495579895) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557968780) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434390181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117758 tailBranch125438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35309157917)`. -/
def tailBranch125440 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35309157917) tailBranch121599 tailBranch125439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch125441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch125440 tailBranch123520

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch125442 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch125441 tailBranch124481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30592302869) (Tr.node (17179869184, 29706014305) (Tr.node
    (17179869184, 29455821983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523989129) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29407010859) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036413996) (Tr.node (17179869184, 29495486466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557954397) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434333557) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117773 tailBranch125453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35303752979)`. -/
def tailBranch125455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35303752979) tailBranch121614 tailBranch125454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch125456 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch125455 tailBranch123535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch125457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch125456 tailBranch124496

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30591936334) (Tr.node (17179869184, 29705388825) (Tr.node
    (17179869184, 29455790020) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29523958835) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29406998437) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30036268454) (Tr.node (17179869184, 29495393052) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29557940017) .nil .nil) (Tr.node (1, 0)
    (Tr.node (17179869184, 29434276941) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch125469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch117788 tailBranch125468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35298370515)`. -/
def tailBranch125470 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35298370515) tailBranch121629 tailBranch125469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch125471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch125470 tailBranch123550

end TernaryGoldbach.MinorArcs.G2TailNum
