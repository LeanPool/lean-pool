/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie037
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie038
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie039
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie040
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42169300240)`. -/
def tailBranch133226 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42169300240) tailBranch133225 tailBranch131305

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch133227 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch133226 tailBranch132266

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch133228 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch133227 tailBranch132747

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123901227)`. -/
def tailBranch133238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123901227) (Tr.node (17179869184, 30157903832) (Tr.node (17179869184,
    29605808501) (Tr.node (17179869184, 29450035839) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503703788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384423538) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29914844725) (Tr.node (17179869184,
    29472787645) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544702603) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408216857) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133238 tailBranch125558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295096646)`. -/
def tailBranch133240 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295096646) tailBranch129399 tailBranch133239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 42020150900)`. -/
def tailBranch133241 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 42020150900) tailBranch133240 tailBranch131320

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch133242 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch133241 tailBranch132281

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch133243 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch133242 tailBranch132762

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123698656)`. -/
def tailBranch133253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123698656) (Tr.node (17179869184, 30157609479) (Tr.node (17179869184,
    29605797603) (Tr.node (17179869184, 29450035776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503702508) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384364383) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29913583484) (Tr.node (17179869184,
    29472750102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544510609) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408209627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133254 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133253 tailBranch125573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35295025506)`. -/
def tailBranch133255 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35295025506) tailBranch129414 tailBranch133254

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41980504147)`. -/
def tailBranch133256 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41980504147) tailBranch133255 tailBranch131335

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch133257 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch133256 tailBranch132296

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch133258 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch133257 tailBranch132777

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31123496351)`. -/
def tailBranch133268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31123496351) (Tr.node (17179869184, 30157315292) (Tr.node (17179869184,
    29605786708) (Tr.node (17179869184, 29450035713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503701228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384305234) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29912322692) (Tr.node (17179869184,
    29472712565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544318653) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408202398) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133268 tailBranch125588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35294954652)`. -/
def tailBranch133270 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35294954652) tailBranch129429 tailBranch133269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41941186417)`. -/
def tailBranch133271 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41941186417) tailBranch133270 tailBranch131350

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch133272 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch133271 tailBranch132311

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch133273 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch133272 tailBranch132792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31122835720)`. -/
def tailBranch133283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31122835720) (Tr.node (17179869184, 30157120734) (Tr.node (17179869184,
    29605768071) (Tr.node (17179869184, 29450035650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503698452) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384249756) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29911062350) (Tr.node (17179869184,
    29472680008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29544106483) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408193557) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133284 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133283 tailBranch125603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35290090666)`. -/
def tailBranch133285 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35290090666) tailBranch129444 tailBranch133284

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41902192292)`. -/
def tailBranch133286 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41902192292) tailBranch133285 tailBranch131365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch133287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch133286 tailBranch132326

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch133288 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch133287 tailBranch132807

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31121455452)`. -/
def tailBranch133298 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31121455452) (Tr.node (17179869184, 30156826937) (Tr.node (17179869184,
    29605749440) (Tr.node (17179869184, 29450035642) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503693608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384190620) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29909684861) (Tr.node (17179869184,
    29472642483) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543914602) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408184717) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133298 tailBranch125618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285246096)`. -/
def tailBranch133300 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285246096) tailBranch129459 tailBranch133299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41901868767)`. -/
def tailBranch133301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41901868767) tailBranch133300 tailBranch131380

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch133302 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch133301 tailBranch132341

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch133303 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch133302 tailBranch132822

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31120795780)`. -/
def tailBranch133313 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31120795780) (Tr.node (17179869184, 30156413668) (Tr.node (17179869184,
    29605721014) (Tr.node (17179869184, 29450035579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503686126) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384135153) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29908425374) (Tr.node (17179869184,
    29472599637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543702523) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408175878) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133313 tailBranch125633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285167704)`. -/
def tailBranch133315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285167704) tailBranch129474 tailBranch133314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41876718170)`. -/
def tailBranch133316 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41876718170) tailBranch133315 tailBranch131395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch133317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch133316 tailBranch132356

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch133318 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch133317 tailBranch132837

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31120136971)`. -/
def tailBranch133328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31120136971) (Tr.node (17179869184, 30156000630) (Tr.node (17179869184,
    29605692595) (Tr.node (17179869184, 29450035516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503678645) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384079691) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29907166335) (Tr.node (17179869184,
    29472556798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543490488) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408167040) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133328 tailBranch125648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35285089622)`. -/
def tailBranch133330 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35285089622) tailBranch129489 tailBranch133329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41851769587)`. -/
def tailBranch133331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41851769587) tailBranch133330 tailBranch131410

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch133332 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch133331 tailBranch132371

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch133333 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch133332 tailBranch132852

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119479023)`. -/
def tailBranch133343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119479023) (Tr.node (17179869184, 30155448115) (Tr.node (17179869184,
    29605673973) (Tr.node (17179869184, 29450035165) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503667957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29384024235) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29906019857) (Tr.node (17179869184,
    29472513964) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543298718) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408158203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133343 tailBranch125663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35280368197)`. -/
def tailBranch133345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35280368197) tailBranch129504 tailBranch133344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41827019801)`. -/
def tailBranch133346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41827019801) tailBranch133345 tailBranch131425

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch133347 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch133346 tailBranch132386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch133348 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch133347 tailBranch132867

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119275751)`. -/
def tailBranch133358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119275751) (Tr.node (17179869184, 30154736060) (Tr.node (17179869184,
    29605645572) (Tr.node (17179869184, 29450035103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503657271) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383972329) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29904980595) (Tr.node (17179869184,
    29472465464) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29543086774) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408150978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133358 tailBranch125678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35263953968)`. -/
def tailBranch133360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35263953968) tailBranch129519 tailBranch133359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802465666)`. -/
def tailBranch133361 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802465666) tailBranch133360 tailBranch131440

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch133362 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch133361 tailBranch132401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch133363 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch133362 tailBranch132882

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119267377)`. -/
def tailBranch133373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119267377) (Tr.node (17179869184, 30154024402) (Tr.node (17179869184,
    29605626958) (Tr.node (17179869184, 29450035040) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503646587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383923854) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29904043217) (Tr.node (17179869184,
    29472410945) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542853656) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408143754) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35259237548)`. -/
def tailBranch133374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35259237548) tailBranch133373 tailBranch125693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133374 tailBranch129534

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133376 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131455 tailBranch133375

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133377 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132416 tailBranch133376

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132897 tailBranch133377

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119259013)`. -/
def tailBranch133388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119259013) (Tr.node (17179869184, 30153313142) (Tr.node (17179869184,
    29605608349) (Tr.node (17179869184, 29450034977) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503635905) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383875385) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29903106172) (Tr.node (17179869184,
    29472356435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542620586) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408136530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254539516)`. -/
def tailBranch133389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254539516) tailBranch133388 tailBranch125708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133389 tailBranch129549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133391 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131470 tailBranch133390

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133392 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132431 tailBranch133391

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132912 tailBranch133392

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133153 tailBranch133393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119057372)`. -/
def tailBranch133403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119057372) (Tr.node (17179869184, 30152761609) (Tr.node (17179869184,
    29605597460) (Tr.node (17179869184, 29450034627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503621450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383830228) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29902169460) (Tr.node (17179869184,
    29472307953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542408764) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408130755) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35254441362)`. -/
def tailBranch133404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35254441362) tailBranch133403 tailBranch125723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133404 tailBranch129564

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133406 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131485 tailBranch133405

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133407 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132446 tailBranch133406

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132927 tailBranch133407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133168 tailBranch133408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31119048945)`. -/
def tailBranch133418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31119048945) (Tr.node (17179869184, 30152349376) (Tr.node (17179869184,
    29605578863) (Tr.node (17179869184, 29450034276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503610770) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383788267) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29901329174) (Tr.node (17179869184,
    29472265146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542217167) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408123533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252110978)`. -/
def tailBranch133419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252110978) tailBranch133418 tailBranch125738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133419 tailBranch129579

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133421 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131500 tailBranch133420

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133422 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132461 tailBranch133421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132942 tailBranch133422

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133183 tailBranch133423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118978974)`. -/
def tailBranch133433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118978974) (Tr.node (17179869184, 30152056080) (Tr.node (17179869184,
    29605560271) (Tr.node (17179869184, 29450034214) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503603295) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383749383) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29900393162) (Tr.node (17179869184,
    29472216680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29542005436) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408117759) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35252017954)`. -/
def tailBranch133434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35252017954) tailBranch133433 tailBranch125753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133434 tailBranch129594

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133436 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131515 tailBranch133435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133437 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132476 tailBranch133436

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132957 tailBranch133437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133198 tailBranch133438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118909093)`. -/
def tailBranch133448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118909093) (Tr.node (17179869184, 30151762947) (Tr.node (17179869184,
    29605541683) (Tr.node (17179869184, 29450034151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503595821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383710502) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29899457480) (Tr.node (17179869184,
    29472168221) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541793749) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408111986) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251925288)`. -/
def tailBranch133449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251925288) tailBranch133448 tailBranch125768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133450 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133449 tailBranch129609

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133451 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131530 tailBranch133450

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133452 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132491 tailBranch133451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132972 tailBranch133452

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133213 tailBranch133453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118900866)`. -/
def tailBranch133463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118900866) (Tr.node (17179869184, 30151568355) (Tr.node (17179869184,
    29605530801) (Tr.node (17179869184, 29450034143) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503590979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383674581) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29898421055) (Tr.node (17179869184,
    29472113754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541582105) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408107498) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35251832976)`. -/
def tailBranch133464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35251832976) tailBranch133463 tailBranch125783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133464 tailBranch129624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133466 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131545 tailBranch133465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133467 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132506 tailBranch133466

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132987 tailBranch133467

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133228 tailBranch133468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118892650)`. -/
def tailBranch133478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118892650) (Tr.node (17179869184, 30151275608) (Tr.node (17179869184,
    29605512225) (Tr.node (17179869184, 29450034134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503583508) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383638664) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29897278812) (Tr.node (17179869184,
    29472052931) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541390653) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408101726) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247420600)`. -/
def tailBranch133479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247420600) tailBranch133478 tailBranch125798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133480 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133479 tailBranch129639

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133481 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131560 tailBranch133480

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133482 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132521 tailBranch133481

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133002 tailBranch133482

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133243 tailBranch133483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118884445)`. -/
def tailBranch133493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118884445) (Tr.node (17179869184, 30151081183) (Tr.node (17179869184,
    29605483918) (Tr.node (17179869184, 29450034126) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503576039) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383605587) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29896243084) (Tr.node (17179869184,
    29471985404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541218373) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408095955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247324813)`. -/
def tailBranch133494 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247324813) tailBranch133493 tailBranch125813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133494 tailBranch129654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133496 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131575 tailBranch133495

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133497 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132536 tailBranch133496

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133017 tailBranch133497

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch133499 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch133258 tailBranch133498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118876251)`. -/
def tailBranch133508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118876251) (Tr.node (17179869184, 30150886866) (Tr.node (17179869184,
    29605455619) (Tr.node (17179869184, 29450034118) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503568570) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383572513) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29895207723) (Tr.node (17179869184,
    29471917886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29541046128) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408090185) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35247229388)`. -/
def tailBranch133509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35247229388) tailBranch133508 tailBranch125828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133509 tailBranch129669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133511 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131590 tailBranch133510

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132551 tailBranch133511

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133032 tailBranch133512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch133514 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch133273 tailBranch133513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133514 tailBranch133394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118680348)`. -/
def tailBranch133523 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118680348) (Tr.node (17179869184, 30150594727) (Tr.node (17179869184,
    29605437053) (Tr.node (17179869184, 29450034055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503557907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383542162) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29894172728) (Tr.node (17179869184,
    29471850378) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540854802) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408085699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242922819)`. -/
def tailBranch133524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242922819) tailBranch133523 tailBranch125843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133524 tailBranch129684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131605 tailBranch133525

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133527 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132566 tailBranch133526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133047 tailBranch133527

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch133529 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch133288 tailBranch133528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133530 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133529 tailBranch133409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118672092)`. -/
def tailBranch133538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118672092) (Tr.node (17179869184, 30150185034) (Tr.node (17179869184,
    29605418492) (Tr.node (17179869184, 29450033706) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503543485) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383509096) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29893138100) (Tr.node (17179869184,
    29471789587) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540643401) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408082335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35242823985)`. -/
def tailBranch133539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35242823985) tailBranch133538 tailBranch125858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133539 tailBranch129699

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133541 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131620 tailBranch133540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132581 tailBranch133541

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133062 tailBranch133542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch133544 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch133303 tailBranch133543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133545 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133544 tailBranch133424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118604500)`. -/
def tailBranch133553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118604500) (Tr.node (17179869184, 30149893160) (Tr.node (17179869184,
    29605390220) (Tr.node (17179869184, 29450033357) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503532825) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383478750) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29892204491) (Tr.node (17179869184,
    29471722099) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540432043) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408079933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35238576729)`. -/
def tailBranch133554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35238576729) tailBranch133553 tailBranch125873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133554 tailBranch129714

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131635 tailBranch133555

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132596 tailBranch133556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133077 tailBranch133557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch133559 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch133318 tailBranch133558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch133560 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch133559 tailBranch133439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118536994)`. -/
def tailBranch133568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118536994) (Tr.node (17179869184, 30149601447) (Tr.node (17179869184,
    29605361956) (Tr.node (17179869184, 29450033008) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503522167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383448408) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29891271214) (Tr.node (17179869184,
    29471654622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540220729) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408077531) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234345292)`. -/
def tailBranch133569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234345292) tailBranch133568 tailBranch125888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133569 tailBranch129729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131650 tailBranch133570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133572 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132611 tailBranch133571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133092 tailBranch133572

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch133574 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch133333 tailBranch133573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch133575 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch133574 tailBranch133454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133576 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133575 tailBranch133515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118165998)`. -/
def tailBranch133583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118165998) (Tr.node (17179869184, 30149309896) (Tr.node (17179869184,
    29605321957) (Tr.node (17179869184, 29450032140) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503507753) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383420670) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29890237755) (Tr.node (17179869184,
    29471587153) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29540029548) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408075130) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234239300)`. -/
def tailBranch133584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234239300) tailBranch133583 tailBranch125903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133584 tailBranch129744

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133586 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131665 tailBranch133585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133587 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132626 tailBranch133586

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133107 tailBranch133587

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch133589 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch133348 tailBranch133588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch133590 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch133589 tailBranch133469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch133591 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch133590 tailBranch133530

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118098433)`. -/
def tailBranch133598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118098433) (Tr.node (17179869184, 30149115932) (Tr.node (17179869184,
    29605268199) (Tr.node (17179869184, 29450031273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503489019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383395418) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29889099085) (Tr.node (17179869184,
    29471526395) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539838406) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408073527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35234133699)`. -/
def tailBranch133599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35234133699) tailBranch133598 tailBranch125918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133599 tailBranch129759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133601 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131680 tailBranch133600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133602 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132641 tailBranch133601

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133122 tailBranch133602

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch133604 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch133363 tailBranch133603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch133605 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch133604 tailBranch133484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch133606 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch133605 tailBranch133545

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch133607 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch133606 tailBranch133576

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31118030954)`. -/
def tailBranch133613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31118030954) (Tr.node (17179869184, 30148999664) (Tr.node (17179869184,
    29605198662) (Tr.node (17179869184, 29450029657) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503465401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29383370169) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29888066320) (Tr.node (17179869184,
    29471471994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29539666374) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408071925) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35232217635)`. -/
def tailBranch133614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35232217635) tailBranch133613 tailBranch125933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133614 tailBranch129774

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133616 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131695 tailBranch133615

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133617 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch132656 tailBranch133616

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch133618 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch133137 tailBranch133617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133618 tailBranch133378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133620 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133499 tailBranch133619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133621 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133560 tailBranch133620

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133622 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133591 tailBranch133621

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch133623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch133607 tailBranch133622

end TernaryGoldbach.MinorArcs.G2TailNum
