/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie011
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie012
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65362 tailBranch67154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch67167 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) (Tr.node (17179869184, 31118892650) (Tr.node (17179869184,
    30151275608) (Tr.node (17179869184, 29605512225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29897278812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588336395) (Tr.node (17179869184,
    29690410163) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522794518) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035556585) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557124008) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67167 tailBranch63583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65376 tailBranch67168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch67181 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) (Tr.node (17179869184, 31118884445) (Tr.node (17179869184,
    30151081183) (Tr.node (17179869184, 29605483918) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29896243084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30588150745) (Tr.node (17179869184,
    29689849525) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522721357) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035555426) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557084217) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67182 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67181 tailBranch63597

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65390 tailBranch67182

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch67195 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) (Tr.node (17179869184, 31118876251) (Tr.node (17179869184,
    30150886866) (Tr.node (17179869184, 29605455619) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29895207723) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587965238) (Tr.node (17179869184,
    29689289055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522648210) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035554267) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557044434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67196 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67195 tailBranch63611

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67197 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65404 tailBranch67196

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch67209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) (Tr.node (17179869184, 31118680348) (Tr.node (17179869184,
    30150594727) (Tr.node (17179869184, 29605437053) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29894172728) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587894636) (Tr.node (17179869184,
    29688667941) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522585145) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035553109) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29557004661) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67209 tailBranch63625

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67211 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65418 tailBranch67210

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch67223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) (Tr.node (17179869184, 31118672092) (Tr.node (17179869184,
    30150185034) (Tr.node (17179869184, 29605418492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29893138100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587709527) (Tr.node (17179869184,
    29687983105) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522512027) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035551918) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556953634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67223 tailBranch63639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65432 tailBranch67224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch67237 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) (Tr.node (17179869184, 31118604500) (Tr.node (17179869184,
    30149893160) (Tr.node (17179869184, 29605390220) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29892204491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587638966) (Tr.node (17179869184,
    29687298475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522448984) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035550763) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556889960) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67237 tailBranch63653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65446 tailBranch67238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch67251 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) (Tr.node (17179869184, 31118536994) (Tr.node (17179869184,
    30149601447) (Tr.node (17179869184, 29605361956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29891271214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587568460) (Tr.node (17179869184,
    29686614049) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522385953) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035549608) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556826301) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67252 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67251 tailBranch63667

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65460 tailBranch67252

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch67265 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) (Tr.node (17179869184, 31118165998) (Tr.node (17179869184,
    30149309896) (Tr.node (17179869184, 29605321957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29890237755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587383999) (Tr.node (17179869184,
    29685862914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522312880) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035539128) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556762656) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67266 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67265 tailBranch63681

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67267 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65474 tailBranch67266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch67279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) (Tr.node (17179869184, 31118098433) (Tr.node (17179869184,
    30149115932) (Tr.node (17179869184, 29605268199) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29889099085) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30587032118) (Tr.node (17179869184,
    29685178879) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522239820) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035537972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556684985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67280 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67279 tailBranch63695

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67281 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65488 tailBranch67280

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch67293 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) (Tr.node (17179869184, 31118030954) (Tr.node (17179869184,
    30148999664) (Tr.node (17179869184, 29605198662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29888066320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586847832) (Tr.node (17179869184,
    29684558767) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522166774) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035527506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556621366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67294 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67293 tailBranch63709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67295 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65502 tailBranch67294

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35230308601)`. -/
def tailBranch67307 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35230308601) (Tr.node (17179869184, 31117963561) (Tr.node (17179869184,
    30148883460) (Tr.node (17179869184, 29605129142) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29887033919) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539494377) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586663690) (Tr.node (17179869184,
    29683938840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522093741) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035517045) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556557762) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67307 tailBranch63723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67309 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65516 tailBranch67308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35220889824)`. -/
def tailBranch67321 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35220889824) (Tr.node (17179869184, 31117596070) (Tr.node (17179869184,
    30148767320) (Tr.node (17179869184, 29605041834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29885896532) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539303360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586593120) (Tr.node (17179869184,
    29683379631) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29522030761) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035487982) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556506798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67322 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67321 tailBranch63737

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65530 tailBranch67322

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35218977712)`. -/
def tailBranch67335 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35218977712) (Tr.node (17179869184, 31117528619) (Tr.node (17179869184,
    30148573930) (Tr.node (17179869184, 29604934723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29884649153) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539092335) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586582628) (Tr.node (17179869184,
    29682877976) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521957757) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035458931) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556467070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67336 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67335 tailBranch63751

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67337 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65544 tailBranch67336

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35217072541)`. -/
def tailBranch67349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35217072541) (Tr.node (17179869184, 31117521239) (Tr.node (17179869184,
    30148283817) (Tr.node (17179869184, 29604847455) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29883402215) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538860313) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586512233) (Tr.node (17179869184,
    29682430720) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521894799) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035402028) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556416132) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67349 tailBranch63765

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67351 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65558 tailBranch67350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35215174261)`. -/
def tailBranch67363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35215174261) (Tr.node (17179869184, 31117513869) (Tr.node (17179869184,
    30147993864) (Tr.node (17179869184, 29604760210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29882155716) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538628340) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586441893) (Tr.node (17179869184,
    29681983598) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521831852) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035345151) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556365206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67363 tailBranch63779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65572 tailBranch67364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35206001234)`. -/
def tailBranch67377 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35206001234) (Tr.node (17179869184, 31117447127) (Tr.node (17179869184,
    30147704071) (Tr.node (17179869184, 29604672987) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29880794398) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538374392) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586431373) (Tr.node (17179869184,
    29681482426) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521778201) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035288297) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556301690) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67377 tailBranch63793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65586 tailBranch67378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35204100250)`. -/
def tailBranch67391 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35204100250) (Tr.node (17179869184, 31117439850) (Tr.node (17179869184,
    30147510963) (Tr.node (17179869184, 29604603549) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29879548738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29538142509) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586361207) (Tr.node (17179869184,
    29680981403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521715280) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035194422) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556238188) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67391 tailBranch63807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65600 tailBranch67392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35202206068)`. -/
def tailBranch67405 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35202206068) (Tr.node (17179869184, 31117373501) (Tr.node (17179869184,
    30147317962) (Tr.node (17179869184, 29604516376) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29878413526) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537910673) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586350678) (Tr.node (17179869184,
    29680423318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521661647) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30035054333) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556174701) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67405 tailBranch63821

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65614 tailBranch67406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35200318638)`. -/
def tailBranch67419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35200318638) (Tr.node (17179869184, 31117307235) (Tr.node (17179869184,
    30147125066) (Tr.node (17179869184, 29604429226) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29877278714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537678884) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586340158) (Tr.node (17179869184,
    29679865399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521608024) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034914304) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556111228) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67419 tailBranch63835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65628 tailBranch67420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch67433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29876249078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537468132) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586329645) (Tr.node (17179869184,
    29679247413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521545141) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034718944) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67433 tailBranch63849

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65642 tailBranch67434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch67447 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29875219804) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29537236442) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586259890) (Tr.node (17179869184,
    29678566329) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521491536) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034579014) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67447 tailBranch63863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65656 tailBranch67448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch67461 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29874086265) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536982834) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586249368) (Tr.node (17179869184,
    29677948693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521428679) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034439143) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67462 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67461 tailBranch63877

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65670 tailBranch67462

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch67475 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29872953124) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536729278) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586238854) (Tr.node (17179869184,
    29677331241) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521365832) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034299333) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67476 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67475 tailBranch63891

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67477 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65684 tailBranch67476

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch67489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29871924864) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536497722) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586235425) (Tr.node (17179869184,
    29676713973) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521312254) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034205615) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67490 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67489 tailBranch63905

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67491 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65698 tailBranch67490

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch67503 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29870996324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536244273) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586187279) (Tr.node (17179869184,
    29676156946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521249433) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034148773) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67504 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67503 tailBranch63919

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67505 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65712 tailBranch67504

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch67517 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29869968822) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29536012807) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30586042853) (Tr.node (17179869184,
    29675657035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521195873) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30034055152) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67517 tailBranch63933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67519 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65726 tailBranch67518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch67531 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29868941680) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535781389) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585898538) (Tr.node (17179869184,
    29675157272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521142323) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033961572) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67532 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67531 tailBranch63947

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65740 tailBranch67532

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch67545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29867810715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535528105) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585850394) (Tr.node (17179869184,
    29674711473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521088783) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033904775) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67546 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67545 tailBranch63961

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67547 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65754 tailBranch67546

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch67559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29866680147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535296776) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585802288) (Tr.node (17179869184,
    29674265806) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29521043756) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033875606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67560 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67559 tailBranch63975

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67561 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65768 tailBranch67560

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch67573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29865440912) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29535086400) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585798773) (Tr.node (17179869184,
    29673870962) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520990238) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033864932) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67573 tailBranch63989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67575 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65782 tailBranch67574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch67587 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29864202112) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534876066) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585795261) (Tr.node (17179869184,
    29673476236) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520936729) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033854263) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67587 tailBranch64003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65796 tailBranch67588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch67601 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29862963746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534665775) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585785189) (Tr.node (17179869184,
    29673030998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520891724) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033852972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67601 tailBranch64017

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65810 tailBranch67602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch67615 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29861834650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534434649) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585717726) (Tr.node (17179869184,
    29672585892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520838237) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033842318) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67615 tailBranch64031

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65824 tailBranch67616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch67629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29860809707) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534224440) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585707646) (Tr.node (17179869184,
    29672191488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520784759) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033841027) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67629 tailBranch64045

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67631 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65838 tailBranch67630

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch67643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29859785122) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29534014273) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585697573) (Tr.node (17179869184,
    29671797201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520731292) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033839736) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67643 tailBranch64059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65852 tailBranch67644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch67657 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29858657286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533804150) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585694145) (Tr.node (17179869184,
    29671352522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520686316) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033838759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67657 tailBranch64073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65866 tailBranch67658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch67671 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29857633383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533613928) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585684112) (Tr.node (17179869184,
    29670958454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520641349) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033837471) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67672 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67671 tailBranch64087

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65880 tailBranch67672

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch67685 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29856708323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533403894) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585674086) (Tr.node (17179869184,
    29670611914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520604134) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033836497) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67686 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67685 tailBranch64101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67687 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65894 tailBranch67686

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch67699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29855783586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533193904) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585664067) (Tr.node (17179869184,
    29670265476) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520566927) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033835523) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67700 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67699 tailBranch64115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67701 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65908 tailBranch67700

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch67713 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29854760827) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29533003790) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585654057) (Tr.node (17179869184,
    29669963461) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520536734) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033834549) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67714 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67713 tailBranch64129

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67715 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65922 tailBranch67714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch67727 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29853738425) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184,
    29669702798) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520499541) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67727 tailBranch64143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67729 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65936 tailBranch67728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch67741 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29852814591) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184,
    29669442212) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520469358) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67742 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67741 tailBranch64157

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65950 tailBranch67742

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch67755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29851891078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184,
    29669181704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520439181) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67755 tailBranch64171

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67757 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65964 tailBranch67756

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch67769 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29850869817) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184,
    29668880084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520409009) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67769 tailBranch64185

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65978 tailBranch67770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch67783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849946916) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184,
    29668619718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520371848) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67783 tailBranch64199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67785 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch65992 tailBranch67784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch67797 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29849117331) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184,
    29668318290) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520334694) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67798 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67797 tailBranch64213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66006 tailBranch67798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch67811 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29848288036) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184,
    29668016951) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520297546) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67811 tailBranch64227

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66020 tailBranch67812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch67825 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29847546965) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184,
    29667715701) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520252691) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67826 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67825 tailBranch64241

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67827 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66034 tailBranch67826

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch67839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846889101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184,
    29667455607) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520199405) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67839 tailBranch64255

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67841 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66048 tailBranch67840

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch67853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29846231466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184,
    29667154548) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520154565) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67853 tailBranch64269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66062 tailBranch67854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch67867 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29845574060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184,
    29666853578) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520109733) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67867 tailBranch64283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66076 tailBranch67868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch67881 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844916883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184,
    29666508699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520056479) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67882 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67881 tailBranch64297

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66090 tailBranch67882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch67895 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29844177219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184,
    29666116954) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519994084) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67896 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67895 tailBranch64311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67897 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66104 tailBranch67896

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch67909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29843437813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184,
    29665675386) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519921826) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67910 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67909 tailBranch64325

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67911 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66118 tailBranch67910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch67923 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29842698664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184,
    29665233949) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519849581) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67924 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67923 tailBranch64339

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67925 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66132 tailBranch67924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch67926 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch67029 tailBranch67925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch67937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841872338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184,
    29664842522) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519787217) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67937 tailBranch64353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66146 tailBranch67938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch67940 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch67043 tailBranch67939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch67951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29841133673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184,
    29664401360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519715001) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67951 tailBranch64367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch66160 tailBranch67952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch67954 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch67057 tailBranch67953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch67965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29840307953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184,
    29664010149) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519642798) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67965 tailBranch64381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch67967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch66174 tailBranch67966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67967 tailBranch67071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch67979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29839482519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184,
    29663619053) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519570608) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67979 tailBranch64395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch67981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch66188 tailBranch67980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67981 tailBranch67085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch67993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29838744564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184,
    29663228073) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519508284) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67993 tailBranch64409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch67995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch66202 tailBranch67994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch67996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch67995 tailBranch67099

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch68007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837919735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184,
    29662787477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519455098) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68007 tailBranch64423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch68009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch66216 tailBranch68008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68009 tailBranch67113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch68021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29837095191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184,
    29662396712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519410323) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68021 tailBranch64437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch68023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch66230 tailBranch68022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68024 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68023 tailBranch67127

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch68035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29836270933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184,
    29662006063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519365555) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68035 tailBranch64451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch68037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch66244 tailBranch68036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68037 tailBranch67141

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch68049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29835533913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184,
    29661565886) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519320796) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68049 tailBranch64465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch68051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch66258 tailBranch68050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68052 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68051 tailBranch67155

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch68063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834879197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184,
    29661073257) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519283717) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68063 tailBranch64479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch68065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch66272 tailBranch68064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68066 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68065 tailBranch67169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch68077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29834142717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184,
    29660633323) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519238976) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68077 tailBranch64493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch68079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch66286 tailBranch68078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68079 tailBranch67183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch68091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29833406491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184,
    29660193519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519194243) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68091 tailBranch64507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch68093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch66300 tailBranch68092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68093 tailBranch67197

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch68105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29832670521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184,
    29659701356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519157181) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68105 tailBranch64521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch68107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch66314 tailBranch68106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68107 tailBranch67211

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch68119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831934805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184,
    29659209338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519120125) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68119 tailBranch64535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch68121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch66328 tailBranch68120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68121 tailBranch67225

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch68133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29831199343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184,
    29658662083) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519090015) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68133 tailBranch64549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch68135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch66342 tailBranch68134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68135 tailBranch67239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch68147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29830464136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184,
    29658114989) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519059910) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68147 tailBranch64563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch68149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch66356 tailBranch68148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68149 tailBranch67253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch68161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829810840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184,
    29657623373) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519036026) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68161 tailBranch64577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch68163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch66370 tailBranch68162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68163 tailBranch67267

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch68175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29829234566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184,
    29657184238) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519012146) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68175 tailBranch64591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch68177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch66384 tailBranch68176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68177 tailBranch67281

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch68189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29828581748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184,
    29656794597) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518982060) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68189 tailBranch64605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch68191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch66398 tailBranch68190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68191 tailBranch67295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch68203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827929155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184,
    29656405069) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518951979) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68203 tailBranch64619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch68205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch66412 tailBranch68204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68206 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68205 tailBranch67309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch68217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29827195361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184,
    29655966351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518928110) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68217 tailBranch64633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch68219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch66426 tailBranch68218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68219 tailBranch67323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch68231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29826461821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184,
    29655475550) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518898042) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68231 tailBranch64647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch68233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch66440 tailBranch68232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68233 tailBranch67337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch68245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825809849) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184,
    29654984893) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518861063) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68245 tailBranch64661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch68247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch66454 tailBranch68246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68247 tailBranch67351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch68259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29825158102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184,
    29654494379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518824090) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68259 tailBranch64675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch68261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch66468 tailBranch68260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68262 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68261 tailBranch67365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch68273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824583013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184,
    29654056131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518779497) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68273 tailBranch64689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch68275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch66482 tailBranch68274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68276 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68275 tailBranch67379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch68287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29824079742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526970341) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184,
    29653667176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518726575) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68287 tailBranch64703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch68289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch66496 tailBranch68288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68289 tailBranch67393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch68301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29823505075) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526891704) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184,
    29653229199) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518673661) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68301 tailBranch64717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch68303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch66510 tailBranch68302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68303 tailBranch67407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch68315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822930606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526813082) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184,
    29652791350) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518620758) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68315 tailBranch64731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch68317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch66524 tailBranch68316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68317 tailBranch67421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch68329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29822280116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526746270) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184,
    29652402709) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518558822) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68329 tailBranch64745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch68331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch66538 tailBranch68330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68332 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68331 tailBranch67435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch68343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821706017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526667683) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184,
    29651965131) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518505936) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68343 tailBranch64759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch68345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch66552 tailBranch68344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68345 tailBranch67449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch68357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29821132116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526576371) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184,
    29651475747) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518461383) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68357 tailBranch64773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch68359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch66566 tailBranch68358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68359 tailBranch67463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch68371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29820558412) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526485077) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184,
    29650986506) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518416839) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68371 tailBranch64787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch68373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch66580 tailBranch68372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68373 tailBranch67477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch68375 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch67926 tailBranch68374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch68385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819908897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526406532) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184,
    29650442626) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518363986) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68385 tailBranch64801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch68387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch66594 tailBranch68386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68387 tailBranch67491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch68389 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch67940 tailBranch68388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch68399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29819335562) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526339774) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184,
    29649953655) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518319456) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68399 tailBranch64815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch68401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch66608 tailBranch68400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68402 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68401 tailBranch67505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch68403 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch67954 tailBranch68402

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch68413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818833608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526273029) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184,
    29649516642) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518282535) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68413 tailBranch64829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch68415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch66622 tailBranch68414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch68416 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch68415 tailBranch67519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68417 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68416 tailBranch67968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch68427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29818331828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526206297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184,
    29649079758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518245621) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68427 tailBranch64843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch68429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch66636 tailBranch68428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch68430 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch68429 tailBranch67533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68431 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68430 tailBranch67982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch68441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817896596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526139578) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184,
    29648643000) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518201119) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68441 tailBranch64857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch68443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch66650 tailBranch68442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch68444 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch68443 tailBranch67547

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68445 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68444 tailBranch67996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch68455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29817395183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526083671) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184,
    29648255200) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518148323) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68455 tailBranch64871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch68457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch66664 tailBranch68456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch68458 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch68457 tailBranch67561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68459 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68458 tailBranch68010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch68469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816822957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526016982) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184,
    29647818712) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518095537) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68469 tailBranch64885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch68471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch66678 tailBranch68470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch68472 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch68471 tailBranch67575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68472 tailBranch68024

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch68483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29816250927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525950307) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184,
    29647382351) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518042760) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68483 tailBranch64899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch68485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch66692 tailBranch68484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch68486 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch68485 tailBranch67589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68486 tailBranch68038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch68497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815603515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525894429) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184,
    29646946118) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517998286) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68497 tailBranch64913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch68499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch66706 tailBranch68498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch68500 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch68499 tailBranch67603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68500 tailBranch68052

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch68511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29815031852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525848393) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184,
    29646510012) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517945531) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68511 tailBranch64927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch68513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch66720 tailBranch68512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch68514 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch68513 tailBranch67617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68514 tailBranch68066

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch68525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29814384910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525811243) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184,
    29646022463) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517901072) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68525 tailBranch64941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch68527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch66734 tailBranch68526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch68528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch68527 tailBranch67631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68528 tailBranch68080

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch68539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813738189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525774100) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184,
    29645535056) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517856620) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68539 tailBranch64955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch68541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch66748 tailBranch68540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch68542 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch68541 tailBranch67645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68542 tailBranch68094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch68553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29813167063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525744884) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184,
    29645099302) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517812177) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68553 tailBranch64969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch68555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch66762 tailBranch68554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch68556 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch68555 tailBranch67659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68556 tailBranch68108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch68567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29812520811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525707758) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184,
    29644712281) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517759465) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68567 tailBranch64983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch68569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch66776 tailBranch68568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch68570 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch68569 tailBranch67673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68570 tailBranch68122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch68581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811950051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525661777) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184,
    29644371078) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517715037) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68581 tailBranch64997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch68583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch66790 tailBranch68582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch68584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch68583 tailBranch67687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68584 tailBranch68136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch68595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29811379486) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525615806) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184,
    29644029974) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517670617) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68595 tailBranch65011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch68597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch66804 tailBranch68596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch68598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch68597 tailBranch67701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68598 tailBranch68150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch68600 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch68375 tailBranch68599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch68609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810809116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525578699) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184,
    29643643318) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517617936) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68609 tailBranch65025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch68611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch66818 tailBranch68610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch68612 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch68611 tailBranch67715

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68612 tailBranch68164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch68614 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch68389 tailBranch68613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch68623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29810309409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525549504) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184,
    29643256774) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517573531) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68623 tailBranch65039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch68625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch66832 tailBranch68624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch68626 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch68625 tailBranch67729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68626 tailBranch68178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch68628 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch68403 tailBranch68627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch68637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809739453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525520314) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184,
    29642821882) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517536691) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68637 tailBranch65053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch68639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch66846 tailBranch68638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch68640 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch68639 tailBranch67743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch68641 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch68640 tailBranch68192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68641 tailBranch68417

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch68651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29809169693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525491131) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184,
    29642387116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517499858) .nil .nil) .nil))
    (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch68652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch68651 tailBranch65067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44125254987)`. -/
def tailBranch68653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44125254987) tailBranch66860 tailBranch68652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch68654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch68653 tailBranch67757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch68655 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch68654 tailBranch68206

end TernaryGoldbach.MinorArcs.G2TailNum
