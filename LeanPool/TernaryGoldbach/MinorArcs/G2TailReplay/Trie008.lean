/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie006
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie007
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch53265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29862963746) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585785189) (Tr.node (17179869184, 29673030998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033852972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555576222) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53265 tailBranch49681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53267 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51474 tailBranch53266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch53279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29861834650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585717726) (Tr.node (17179869184, 29672585892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033842318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555554770) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53279 tailBranch49695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53281 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51488 tailBranch53280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch53293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29860809707) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585707646) (Tr.node (17179869184, 29672191488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033841027) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555524955) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53293 tailBranch49709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51502 tailBranch53294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch53307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29859785122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585697573) (Tr.node (17179869184, 29671797201) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033839736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555495147) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53307 tailBranch49723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51516 tailBranch53308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch53321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29858657286) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585694145) (Tr.node (17179869184, 29671352522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033838759) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555473705) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53321 tailBranch49737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51530 tailBranch53322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch53335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29857633383) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585684112) (Tr.node (17179869184, 29670958454) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033837471) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555452268) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53336 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53335 tailBranch49751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51544 tailBranch53336

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch53349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29856708323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585674086) (Tr.node (17179869184, 29670611914) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033836497) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555422485) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53349 tailBranch49765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51558 tailBranch53350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch53363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29855783586) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585664067) (Tr.node (17179869184, 29670265476) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033835523) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555392708) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53363 tailBranch49779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51572 tailBranch53364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch53377 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29854760827) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585654057) (Tr.node (17179869184, 29669963461) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033834549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555353224) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53377 tailBranch49793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51586 tailBranch53378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch53391 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29853738425) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585587496) (Tr.node (17179869184, 29669702798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033833576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555302671) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53391 tailBranch49807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51600 tailBranch53392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch53405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29852814591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585577477) (Tr.node (17179869184, 29669442212) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033823950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555263202) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53405 tailBranch49821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51614 tailBranch53406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch53419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29851891078) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585567465) (Tr.node (17179869184, 29669181704) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033814328) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555223743) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53419 tailBranch49835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51628 tailBranch53420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch53433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29850869817) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585501177) (Tr.node (17179869184, 29668880084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033813352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555184292) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53433 tailBranch49849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51642 tailBranch53434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch53447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849946916) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585329257) (Tr.node (17179869184, 29668619718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033803744) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555133793) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53447 tailBranch49863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51656 tailBranch53448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch53461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849117331) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30585157466) (Tr.node (17179869184, 29668318290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033776601) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555070889) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53462 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53461 tailBranch49877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51670 tailBranch53462

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch53475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29848288036) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584985804) (Tr.node (17179869184, 29668016951) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033749470) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29555008000) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53476 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53475 tailBranch49891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51684 tailBranch53476

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch53489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29847546965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584659877) (Tr.node (17179869184, 29667715701) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033695949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554957530) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53489 tailBranch49905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51698 tailBranch53490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch53503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846889101) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584488376) (Tr.node (17179869184, 29667455607) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033642450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554918110) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53503 tailBranch49919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51712 tailBranch53504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch53517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846231466) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584422023) (Tr.node (17179869184, 29667154548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033615334) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554867666) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53517 tailBranch49933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51726 tailBranch53518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch53531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29845574060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584355719) (Tr.node (17179869184, 29666853578) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033588230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554817233) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53531 tailBranch49947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51740 tailBranch53532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch53545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844916883) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584184795) (Tr.node (17179869184, 29666508699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033578606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554754429) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53545 tailBranch49961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51754 tailBranch53546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch53559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844177219) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30584118531) (Tr.node (17179869184, 29666116954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033577606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554691640) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53559 tailBranch49975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51768 tailBranch53560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch53573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29843437813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583947958) (Tr.node (17179869184, 29665675386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033576396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554641236) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53573 tailBranch49989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51782 tailBranch53574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch53587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29842698664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583777513) (Tr.node (17179869184, 29665233949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033575186) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554590843) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53587 tailBranch50003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51796 tailBranch53588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch53601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841872338) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583607195) (Tr.node (17179869184, 29664842522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033574190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554551467) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53601 tailBranch50017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51810 tailBranch53602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch53615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841133673) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583540949) (Tr.node (17179869184, 29664401360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033573195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554521746) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53615 tailBranch50031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch51824 tailBranch53616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch53629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29840307953) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583370980) (Tr.node (17179869184, 29664010149) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033572201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554500322) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53629 tailBranch50045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch53631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch51838 tailBranch53630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch53643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29839482519) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30583201137) (Tr.node (17179869184, 29663619053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033571207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554478902) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53643 tailBranch50059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch53645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch51852 tailBranch53644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch53657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29838744564) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30582880091) (Tr.node (17179869184, 29663228073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033570007) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554464418) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53657 tailBranch50073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch53659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch51866 tailBranch53658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch53671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837919735) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30582360442) (Tr.node (17179869184, 29662787477) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033559857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554449937) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53671 tailBranch50087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch53673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch51880 tailBranch53672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch53685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837095191) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30581594997) (Tr.node (17179869184, 29662396712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033558656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554435459) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53685 tailBranch50101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch53687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch51894 tailBranch53686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch53699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29836270933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30580830120) (Tr.node (17179869184, 29662006063) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033557456) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554420985) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53699 tailBranch50115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch53701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch51908 tailBranch53700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch53713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29835533913) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30579772920) (Tr.node (17179869184, 29661565886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033556473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554399596) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53713 tailBranch50129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch53715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch51922 tailBranch53714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch53727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834879197) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30578716502) (Tr.node (17179869184, 29661073257) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033555276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554385127) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53727 tailBranch50143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch53729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch51936 tailBranch53728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch53741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834142717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30577321613) (Tr.node (17179869184, 29660633323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033554079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554363749) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53741 tailBranch50157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch53743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch51950 tailBranch53742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch53755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29833406491) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30575927756) (Tr.node (17179869184, 29660193519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033552883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554342377) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53755 tailBranch50171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch53757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch51964 tailBranch53756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch53769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29832670521) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30574873213) (Tr.node (17179869184, 29659701356) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033551907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554321009) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53769 tailBranch50185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch53771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch51978 tailBranch53770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch53783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831934805) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30573481681) (Tr.node (17179869184, 29659209338) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033542493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554306549) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53783 tailBranch50199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch53785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch51992 tailBranch53784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch53797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831199343) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30571707111) (Tr.node (17179869184, 29658662083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033516005) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554297649) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53797 tailBranch50213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch53799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch52006 tailBranch53798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch53811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29830464136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30569933848) (Tr.node (17179869184, 29658114989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033489529) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554288752) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53811 tailBranch50227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch53813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch52020 tailBranch53812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch53825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829810840) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30567732354) (Tr.node (17179869184, 29657623373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033437389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554284068) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53825 tailBranch50241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch53827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch52034 tailBranch53826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch53839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829234566) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30565961404) (Tr.node (17179869184, 29657184238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033351004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554275176) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53839 tailBranch50255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch53841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch52048 tailBranch53840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch53853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29828581748) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30564191756) (Tr.node (17179869184, 29656794597) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033221815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554260739) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53853 tailBranch50269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch53855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch52062 tailBranch53854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch53867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827929155) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30562423409) (Tr.node (17179869184, 29656405069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30033092679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554246305) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53867 tailBranch50283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch53869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch52076 tailBranch53868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch53881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827195361) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30561037183) (Tr.node (17179869184, 29655966351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032963598) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554224996) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53881 tailBranch50297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch53883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch52090 tailBranch53882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch53895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29826461821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30559986162) (Tr.node (17179869184, 29655475550) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032877310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554195482) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53895 tailBranch50311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch53897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch52104 tailBranch53896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch53909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825809849) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30558602232) (Tr.node (17179869184, 29654984893) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032748356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554174181) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53909 tailBranch50325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch53911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch52118 tailBranch53910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch53923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825158102) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30557219315) (Tr.node (17179869184, 29654494379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032619457) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554152885) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53923 tailBranch50339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch53925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch52132 tailBranch53924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53926 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53925 tailBranch53029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch53937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824583013) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30555458918) (Tr.node (17179869184, 29654056131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032439442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554131594) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53937 tailBranch50353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch53939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch52146 tailBranch53938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53939 tailBranch53043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch53951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824079742) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30553276197) (Tr.node (17179869184, 29653667176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032199848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554102113) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53951 tailBranch50367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch53953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch52160 tailBranch53952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53953 tailBranch53057

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch53965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29823505075) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30551518082) (Tr.node (17179869184, 29653229199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30032019961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554080829) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53965 tailBranch50381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch53967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch52174 tailBranch53966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53967 tailBranch53071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch53979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822930606) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30549761251) (Tr.node (17179869184, 29652791350) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30031840148) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554059551) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53979 tailBranch50395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch53981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch52188 tailBranch53980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53981 tailBranch53085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch53993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822280116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30548005703) (Tr.node (17179869184, 29652402709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30031600908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554030093) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53993 tailBranch50409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch53995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch52202 tailBranch53994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch53996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53995 tailBranch53099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch54007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821706017) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30546627289) (Tr.node (17179869184, 29651965131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30031361768) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29554008823) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54007 tailBranch50423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch54009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch52216 tailBranch54008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54009 tailBranch53113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch54021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821132116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30544874592) (Tr.node (17179869184, 29651475747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30031182135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553994406) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54021 tailBranch50437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch54023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch52230 tailBranch54022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54023 tailBranch53127

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch54035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29820558412) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30543123171) (Tr.node (17179869184, 29650986506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30031002576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553979993) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54035 tailBranch50451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch54037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch52244 tailBranch54036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54037 tailBranch53141

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch54049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819908897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30541747255) (Tr.node (17179869184, 29650442626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30030763788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553958741) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54049 tailBranch50465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch54051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch52258 tailBranch54050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54051 tailBranch53155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch54063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819335562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30540701143) (Tr.node (17179869184, 29649953655) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30030457403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553937492) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54063 tailBranch50479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch54065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch52272 tailBranch54064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54065 tailBranch53169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch54077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818833608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30539655792) (Tr.node (17179869184, 29649516642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30030075072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553908088) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54077 tailBranch50493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch54079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch52286 tailBranch54078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch54080 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch54079 tailBranch53183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch54091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818331828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30538611201) (Tr.node (17179869184, 29649079758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30029692901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553878691) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54091 tailBranch50507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch54093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch52300 tailBranch54092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch54094 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch54093 tailBranch53197

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch54105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817896596) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30537567368) (Tr.node (17179869184, 29648643000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30029310889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553857454) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54105 tailBranch50521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch54107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch52314 tailBranch54106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch54108 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch54107 tailBranch53211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch54119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817395183) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30536806652) (Tr.node (17179869184, 29648255200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30029004924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553836221) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54119 tailBranch50535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch54121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch52328 tailBranch54120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch54122 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch54121 tailBranch53225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch54133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816822957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30535764553) (Tr.node (17179869184, 29647818712) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30028699086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553806848) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54133 tailBranch50549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch54135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch52342 tailBranch54134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch54136 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch54135 tailBranch53239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch54147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816250927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30534723209) (Tr.node (17179869184, 29647382351) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30028393375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553777481) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54147 tailBranch50563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch54149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch52356 tailBranch54148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch54150 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch54149 tailBranch53253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch54161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815603515) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30533963769) (Tr.node (17179869184, 29646946118) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30028012098) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553756259) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54161 tailBranch50577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch54163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch52370 tailBranch54162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch54164 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch54163 tailBranch53267

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch54175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815031852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30532924150) (Tr.node (17179869184, 29646510012) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30027546990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553726907) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54175 tailBranch50591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch54177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch52384 tailBranch54176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch54178 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch54177 tailBranch53281

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch54189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29814384910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30531560952) (Tr.node (17179869184, 29646022463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30027165996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553697562) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54189 tailBranch50605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch54191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch52398 tailBranch54190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch54192 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch54191 tailBranch53295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch54203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813738189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30530198738) (Tr.node (17179869184, 29645535056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30026785161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553668223) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54203 tailBranch50619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch54205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch52412 tailBranch54204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch54206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch54205 tailBranch53309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch54217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813167063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30528470277) (Tr.node (17179869184, 29645099302) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30026320705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553629451) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54217 tailBranch50633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch54219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch52426 tailBranch54218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch54220 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch54219 tailBranch53323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch54231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29812520811) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30526743062) (Tr.node (17179869184, 29644712281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30025764416) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553579939) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54231 tailBranch50647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch54233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch52440 tailBranch54232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch54234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch54233 tailBranch53337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch54245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811950051) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30524607275) (Tr.node (17179869184, 29644371078) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30025108102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553530437) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54245 tailBranch50661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch54247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch52454 tailBranch54246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch54248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch54247 tailBranch53351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch54259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811379486) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30522473026) (Tr.node (17179869184, 29644029974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30024452060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553480947) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54259 tailBranch50675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch54261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch52468 tailBranch54260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch54262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch54261 tailBranch53365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch54273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810809116) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30519888217) (Tr.node (17179869184, 29643643318) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30023896383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553442203) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54273 tailBranch50689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch54275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch52482 tailBranch54274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch54276 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch54275 tailBranch53379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch54287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810309409) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30517756728) (Tr.node (17179869184, 29643256774) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30023240928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553392738) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54287 tailBranch50703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch54289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch52496 tailBranch54288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch54290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch54289 tailBranch53393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch54301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809739453) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30515175975) (Tr.node (17179869184, 29642821882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30022685672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553331248) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54301 tailBranch50717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch54303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch52510 tailBranch54302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch54304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch54303 tailBranch53407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch54315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809169693) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30512597074) (Tr.node (17179869184, 29642387116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30022130645) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553269772) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54315 tailBranch50731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch54317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch52524 tailBranch54316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch54318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch54317 tailBranch53421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch54329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29808670450) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30509527437) (Tr.node (17179869184, 29642000882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30021476089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553194978) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54329 tailBranch50745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43783261201)`. -/
def tailBranch54331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43783261201) tailBranch52538 tailBranch54330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch54332 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch54331 tailBranch53435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch54343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29808101103) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30506951898) (Tr.node (17179869184, 29641566383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30020921482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553133527) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54343 tailBranch50759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 43174824277)`. -/
def tailBranch54345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 43174824277) tailBranch52552 tailBranch54344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch54346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch54345 tailBranch53449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch54357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29807602178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30504378204) (Tr.node (17179869184, 29641080809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30020458475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553084104) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54357 tailBranch50773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42836764224)`. -/
def tailBranch54359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42836764224) tailBranch52566 tailBranch54358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch54360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch54359 tailBranch53463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch54371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29807103424) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30501806354) (Tr.node (17179869184, 29640595376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30019995659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29553034692) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54371 tailBranch50787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42501606009)`. -/
def tailBranch54373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42501606009) tailBranch52580 tailBranch54372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch54374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch54373 tailBranch53477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch54375 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch54374 tailBranch53926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch54385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29806670357) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30498746603) (Tr.node (17179869184, 29640161227) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30019533035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552995991) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54385 tailBranch50801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch54387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch52594 tailBranch54386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch54388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch54387 tailBranch53491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch54389 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch54388 tailBranch53940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch54399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29806237437) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30496178095) (Tr.node (17179869184, 29639676091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30018979462) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552966689) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54399 tailBranch50815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch54401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch52608 tailBranch54400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch54402 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch54401 tailBranch53505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch54403 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch54402 tailBranch53954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch54413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805865488) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30494057263) (Tr.node (17179869184, 29639191095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30018326868) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552945478) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54413 tailBranch50829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch54415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch52622 tailBranch54414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch54416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch54415 tailBranch53519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch54417 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch54416 tailBranch53968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch54427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805493666) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30491937945) (Tr.node (17179869184, 29638706241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30017674544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552924272) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54427 tailBranch50843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch54429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch52636 tailBranch54428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch54430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch54429 tailBranch53533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch54431 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch54430 tailBranch53982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch54441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29805061231) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30489375601) (Tr.node (17179869184, 29638272552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30017022489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552903070) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54441 tailBranch50857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch54443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch52650 tailBranch54442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch54444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch54443 tailBranch53547

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch54445 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch54444 tailBranch53996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch54455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29804563656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30486328936) (Tr.node (17179869184, 29637838988) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30016469710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552888647) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54455 tailBranch50871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch54457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch52664 tailBranch54456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch54458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch54457 tailBranch53561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch54459 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch54458 tailBranch54010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch54469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29803996421) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30482756833) (Tr.node (17179869184, 29637453683) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30016007943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552874227) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54469 tailBranch50885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch54471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch52678 tailBranch54470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch54472 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch54471 tailBranch53575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch54473 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch54472 tailBranch54024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch54483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29803429379) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30479187272) (Tr.node (17179869184, 29637068490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30015546366) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552859810) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54483 tailBranch50899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch54485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch52692 tailBranch54484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch54486 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch54485 tailBranch53589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch54487 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch54486 tailBranch54038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch54497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802932266) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30475052154) (Tr.node (17179869184, 29636635332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30015167488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552845396) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54497 tailBranch50913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch54499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch52706 tailBranch54498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch54500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch54499 tailBranch53603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch54501 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch54500 tailBranch54052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch54511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802500438) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30471487280) (Tr.node (17179869184, 29636250348) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30014788766) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552836449) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54511 tailBranch50927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch54513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch52720 tailBranch54512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch54514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch54513 tailBranch53617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch54515 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch54514 tailBranch54066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch54525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29802068757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30468449644) (Tr.node (17179869184, 29635817455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30014327829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552831671) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch54526 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch54525 tailBranch50941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54526 tailBranch52734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53631 tailBranch54527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54080 tailBranch54528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch54539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801637222) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30465414163) (Tr.node (17179869184, 29635384687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013867082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552826894) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch54540 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch54539 tailBranch50955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54540 tailBranch52748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53645 tailBranch54541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54094 tailBranch54542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch54553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29801140852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30462862419) (Tr.node (17179869184, 29635000010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013488763) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552817956) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch54554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch54553 tailBranch50969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54554 tailBranch52762

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53659 tailBranch54555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54108 tailBranch54556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch54567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800575160) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30459831599) (Tr.node (17179869184, 29634567507) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30013184696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552809019) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch54568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch54567 tailBranch50983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54568 tailBranch52776

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53673 tailBranch54569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54122 tailBranch54570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch54581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29800079104) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30456281281) (Tr.node (17179869184, 29634084405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012946727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552794634) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch54582 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch54581 tailBranch50997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54582 tailBranch52790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53687 tailBranch54583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54136 tailBranch54584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch54595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799583217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30452733477) (Tr.node (17179869184, 29633601444) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012708856) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552780253) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch54596 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch54595 tailBranch51011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54597 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54596 tailBranch52804

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53701 tailBranch54597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54150 tailBranch54598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54375 tailBranch54599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch54609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29799152308) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30449188182) (Tr.node (17179869184, 29633169287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012405220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552771320) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch54610 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch54609 tailBranch51025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54611 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54610 tailBranch52818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54612 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53715 tailBranch54611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54164 tailBranch54612

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54389 tailBranch54613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch54623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798721544) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30446164872) (Tr.node (17179869184, 29632785085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30012027869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552766544) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch54624 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch54623 tailBranch51039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54625 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54624 tailBranch52832

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54626 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53729 tailBranch54625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54178 tailBranch54626

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54403 tailBranch54627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch54637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29798351119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30442624968) (Tr.node (17179869184, 29632445993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30011650671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552764633) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch54638 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch54637 tailBranch51053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54639 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54638 tailBranch52846

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53743 tailBranch54639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54192 tailBranch54640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch54642 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch54417 tailBranch54641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch54651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797980818) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30439087563) (Tr.node (17179869184, 29632107000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30011273629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552762722) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch54652 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch54651 tailBranch51067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54652 tailBranch52860

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53757 tailBranch54653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54206 tailBranch54654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch54656 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch54431 tailBranch54655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch54665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797550535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30434994455) (Tr.node (17179869184, 29631768104) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010815074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552760811) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch54666 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch54665 tailBranch51081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54667 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54666 tailBranch52874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53771 tailBranch54667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54220 tailBranch54668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch54670 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch54445 tailBranch54669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch54679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29797055813) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30430305992) (Tr.node (17179869184, 29631384386) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010438308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552756041) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch54680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch54679 tailBranch51095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54681 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54680 tailBranch52888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53785 tailBranch54681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54234 tailBranch54682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch54684 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch54459 tailBranch54683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch54693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29796492207) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30426218245) (Tr.node (17179869184, 29631045673) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30010135247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552751273) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch54694 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch54693 tailBranch51109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54695 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54694 tailBranch52902

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch53799 tailBranch54695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54248 tailBranch54696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch54698 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch54473 tailBranch54697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch54707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29795928791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30422133375) (Tr.node (17179869184, 29630707058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 30009832310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29552746505) .nil
    .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch54708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch54707 tailBranch51123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch54709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch54708 tailBranch52916

end TernaryGoldbach.MinorArcs.G2TailNum
