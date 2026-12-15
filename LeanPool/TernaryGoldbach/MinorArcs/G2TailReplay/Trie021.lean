/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie019
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie020
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35191380678)`. -/
def tailBranch88937 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35191380678) (Tr.node (17179869184, 31116948674) (Tr.node (17179869184,
    30147009067) (Tr.node (17179869184, 29604359834) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503323777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29876249078) (Tr.node (17179869184, 29471009086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537468132) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586329645) (Tr.node (17179869184, 29679247413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521545141) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034718944) (Tr.node (17179869184, 29492081638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29556060349) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88937 tailBranch85353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88939 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87146 tailBranch88938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88940 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88043 tailBranch88939

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35170275862)`. -/
def tailBranch88951 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35170275862) (Tr.node (17179869184, 31116066353) (Tr.node (17179869184,
    30146893132) (Tr.node (17179869184, 29604306170) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503318932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29875219804) (Tr.node (17179869184, 29470976606) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29537236442) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586259890) (Tr.node (17179869184, 29678566329) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521491536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034579014) (Tr.node (17179869184, 29492021489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555996908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88952 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88951 tailBranch85367

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87160 tailBranch88952

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88057 tailBranch88953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35131996631)`. -/
def tailBranch88965 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35131996631) (Tr.node (17179869184, 31115708181) (Tr.node (17179869184,
    30146834534) (Tr.node (17179869184, 29604266211) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503314088) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29874086265) (Tr.node (17179869184, 29470944130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536982834) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586249368) (Tr.node (17179869184, 29677948693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521428679) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034439143) (Tr.node (17179869184, 29491953869) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555946050) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88966 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88965 tailBranch85381

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88967 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87174 tailBranch88966

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88071 tailBranch88967

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35093851950)`. -/
def tailBranch88979 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35093851950) (Tr.node (17179869184, 31115350458) (Tr.node (17179869184,
    30146775969) (Tr.node (17179869184, 29604226262) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503309245) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29872953124) (Tr.node (17179869184, 29470911659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536729278) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586238854) (Tr.node (17179869184, 29677331241) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521365832) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034299333) (Tr.node (17179869184, 29491886258) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555895203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88980 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88979 tailBranch85395

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88981 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87188 tailBranch88980

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88982 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88085 tailBranch88981

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 35033795181)`. -/
def tailBranch88993 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 35033795181) (Tr.node (17179869184, 31115283506) (Tr.node (17179869184,
    30146755299) (Tr.node (17179869184, 29604197989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503306454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29871924864) (Tr.node (17179869184, 29470883772) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536497722) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586235425) (Tr.node (17179869184, 29676713973) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521312254) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034205615) (Tr.node (17179869184, 29491826136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555855539) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88994 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88993 tailBranch85409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88995 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87202 tailBranch88994

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch88996 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88099 tailBranch88995

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34947079704)`. -/
def tailBranch89007 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34947079704) (Tr.node (17179869184, 31114927186) (Tr.node (17179869184,
    30146753215) (Tr.node (17179869184, 29604169723) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503301613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29870996324) (Tr.node (17179869184, 29470860121) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536244273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586187279) (Tr.node (17179869184, 29676156946) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521249433) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034148773) (Tr.node (17179869184, 29491758548) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555804718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89008 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89007 tailBranch85423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87216 tailBranch89008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89010 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch88113 tailBranch89009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34887356024)`. -/
def tailBranch89021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34887356024) (Tr.node (17179869184, 31114054355) (Tr.node (17179869184,
    30146732584) (Tr.node (17179869184, 29604141465) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503298823) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29869968822) (Tr.node (17179869184, 29470840355) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29536012807) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30586042853) (Tr.node (17179869184, 29675657035) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521195873) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30034055152) (Tr.node (17179869184, 29491698442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555753908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89021 tailBranch85437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87230 tailBranch89022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch89024 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch88127 tailBranch89023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34827839359)`. -/
def tailBranch89035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34827839359) (Tr.node (17179869184, 31113182615) (Tr.node (17179869184,
    30146711963) (Tr.node (17179869184, 29604113213) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503296034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29868941680) (Tr.node (17179869184, 29470820592) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535781389) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585898538) (Tr.node (17179869184, 29675157272) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521142323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033961572) (Tr.node (17179869184, 29491638346) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555703110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89035 tailBranch85451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89037 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87244 tailBranch89036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch89038 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch88141 tailBranch89037

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34768528279)`. -/
def tailBranch89049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34768528279) (Tr.node (17179869184, 31112311962) (Tr.node (17179869184,
    30146691354) (Tr.node (17179869184, 29604094606) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503294733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29867810715) (Tr.node (17179869184, 29470796953) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535528105) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585850394) (Tr.node (17179869184, 29674711473) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521088783) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033904775) (Tr.node (17179869184, 29491585290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555663476) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89049 tailBranch85465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87258 tailBranch89050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch89052 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch88155 tailBranch89051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34683304980)`. -/
def tailBranch89063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34683304980) (Tr.node (17179869184, 31110703336) (Tr.node (17179869184,
    30146633137) (Tr.node (17179869184, 29604066372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503293432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29866680147) (Tr.node (17179869184, 29470769090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535296776) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585802288) (Tr.node (17179869184, 29674265806) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29521043756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033875606) (Tr.node (17179869184, 29491538833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555633616) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89063 tailBranch85479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87272 tailBranch89064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch89066 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch88169 tailBranch89065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34624319530)`. -/
def tailBranch89077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34624319530) (Tr.node (17179869184, 31108134659) (Tr.node (17179869184,
    30146574951) (Tr.node (17179869184, 29604038146) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503290645) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29865440912) (Tr.node (17179869184, 29470736660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29535086400) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585798773) (Tr.node (17179869184, 29673870962) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520990238) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033864932) (Tr.node (17179869184, 29491492383) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555612147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89077 tailBranch85493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87286 tailBranch89078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch89080 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch88183 tailBranch89079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34565535739)`. -/
def tailBranch89091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34565535739) (Tr.node (17179869184, 31105569175) (Tr.node (17179869184,
    30146516797) (Tr.node (17179869184, 29604009926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503287858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29864202112) (Tr.node (17179869184, 29470704235) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534876066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585795261) (Tr.node (17179869184, 29673476236) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520936729) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033854263) (Tr.node (17179869184, 29491445940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555590683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89091 tailBranch85507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87300 tailBranch89092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch89094 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch88197 tailBranch89093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34481375321)`. -/
def tailBranch89105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34481375321) (Tr.node (17179869184, 31103964435) (Tr.node (17179869184,
    30146496187) (Tr.node (17179869184, 29603970099) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503285071) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29862963746) (Tr.node (17179869184, 29470666897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534665775) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585785189) (Tr.node (17179869184, 29673030998) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520891724) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033852972) (Tr.node (17179869184, 29491405653) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555576222) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89105 tailBranch85521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87314 tailBranch89106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch89108 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch88211 tailBranch89107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34397500677)`. -/
def tailBranch89119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34397500677) (Tr.node (17179869184, 31103094534) (Tr.node (17179869184,
    30146494063) (Tr.node (17179869184, 29603916678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503283771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29861834650) (Tr.node (17179869184, 29470629566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534434649) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585717726) (Tr.node (17179869184, 29672585892) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520838237) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033842318) (Tr.node (17179869184, 29491371083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555554770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89119 tailBranch85535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87328 tailBranch89120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch89122 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch88225 tailBranch89121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34339156900)`. -/
def tailBranch89133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34339156900) (Tr.node (17179869184, 31101494812) (Tr.node (17179869184,
    30146473491) (Tr.node (17179869184, 29603863270) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503280986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29860809707) (Tr.node (17179869184, 29470586979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534224440) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585707646) (Tr.node (17179869184, 29672191488) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520784759) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033841027) (Tr.node (17179869184, 29491341789) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555524955) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89133 tailBranch85549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87342 tailBranch89134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch89136 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch88239 tailBranch89135

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34281009897)`. -/
def tailBranch89147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34281009897) (Tr.node (17179869184, 31099897069) (Tr.node (17179869184,
    30146452930) (Tr.node (17179869184, 29603809876) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503278201) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29859785122) (Tr.node (17179869184, 29470544399) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29534014273) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585697573) (Tr.node (17179869184, 29671797201) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520731292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033839736) (Tr.node (17179869184, 29491312501) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555495147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89147 tailBranch85563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87356 tailBranch89148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch89150 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch88253 tailBranch89149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34223058347)`. -/
def tailBranch89161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34223058347) (Tr.node (17179869184, 31099028862) (Tr.node (17179869184,
    30146395063) (Tr.node (17179869184, 29603740919) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503275417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29858657286) (Tr.node (17179869184, 29470507082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533804150) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585694145) (Tr.node (17179869184, 29671352522) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520686316) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033838759) (Tr.node (17179869184, 29491277948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555473705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89161 tailBranch85577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87370 tailBranch89162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch89164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch88267 tailBranch89163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34185628575)`. -/
def tailBranch89175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34185628575) (Tr.node (17179869184, 31098161726) (Tr.node (17179869184,
    30146281078) (Tr.node (17179869184, 29603654423) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503270591) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29857633383) (Tr.node (17179869184, 29470474680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533613928) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585684112) (Tr.node (17179869184, 29670958454) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520641349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033837471) (Tr.node (17179869184, 29491248668) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555452268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89175 tailBranch85591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89177 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87384 tailBranch89176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch89178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch88281 tailBranch89177

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34164160668)`. -/
def tailBranch89189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34164160668) (Tr.node (17179869184, 31097801257) (Tr.node (17179869184,
    30146223248) (Tr.node (17179869184, 29603585498) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503265766) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29856708323) (Tr.node (17179869184, 29470437374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533403894) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585674086) (Tr.node (17179869184, 29670611914) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520604134) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033836497) (Tr.node (17179869184, 29491224223) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555422485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89189 tailBranch85605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89191 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87398 tailBranch89190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch89192 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch88295 tailBranch89191

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34142764203)`. -/
def tailBranch89203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34142764203) (Tr.node (17179869184, 31097441232) (Tr.node (17179869184,
    30146165449) (Tr.node (17179869184, 29603516591) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503260941) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29855783586) (Tr.node (17179869184, 29470400074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533193904) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585664067) (Tr.node (17179869184, 29670265476) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520566927) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033835523) (Tr.node (17179869184, 29491199781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555392708) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89203 tailBranch85619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89205 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87412 tailBranch89204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch89206 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch88309 tailBranch89205

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34132789985)`. -/
def tailBranch89217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34132789985) (Tr.node (17179869184, 31096578801) (Tr.node (17179869184,
    30146144869) (Tr.node (17179869184, 29603463247) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503258158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29854760827) (Tr.node (17179869184, 29470362779) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29533003790) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585654057) (Tr.node (17179869184, 29669963461) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520536734) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033834549) (Tr.node (17179869184, 29491179736) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555353224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89217 tailBranch85633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89219 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87426 tailBranch89218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch89220 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch88323 tailBranch89219

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch89231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29853738425) (Tr.node (17179869184, 29470325489) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532832558) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585587496) (Tr.node (17179869184, 29669702798) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520499541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033833576) (Tr.node (17179869184, 29491155303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555302671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89231 tailBranch85647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87440 tailBranch89232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch89234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch88337 tailBranch89233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch89245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29852814591) (Tr.node (17179869184, 29470282957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532642526) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585577477) (Tr.node (17179869184, 29669442212) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520469358) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033823950) (Tr.node (17179869184, 29491126049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555263202) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89245 tailBranch85661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89247 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87454 tailBranch89246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch89248 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch88351 tailBranch89247

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch89259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29851891078) (Tr.node (17179869184, 29470240431) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532452533) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585567465) (Tr.node (17179869184, 29669181704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520439181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033814328) (Tr.node (17179869184, 29491096800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555223743) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89259 tailBranch85675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89261 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87468 tailBranch89260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch89262 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch88365 tailBranch89261

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch89273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29850869817) (Tr.node (17179869184, 29470192322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532262578) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585501177) (Tr.node (17179869184, 29668880084) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520409009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033813352) (Tr.node (17179869184, 29491062300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555184292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89273 tailBranch85689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87482 tailBranch89274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch89276 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch88379 tailBranch89275

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch89287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849946916) (Tr.node (17179869184, 29470144219) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29532072662) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585329257) (Tr.node (17179869184, 29668619718) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520371848) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033803744) (Tr.node (17179869184, 29491027806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555133793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89287 tailBranch85703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87496 tailBranch89288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch89290 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch88393 tailBranch89289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch89301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29849117331) (Tr.node (17179869184, 29470090191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531862999) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30585157466) (Tr.node (17179869184, 29668318290) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520334694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033776601) (Tr.node (17179869184, 29490987631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555070889) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89301 tailBranch85717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87510 tailBranch89302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch89304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch88407 tailBranch89303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch89315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29848288036) (Tr.node (17179869184, 29470036171) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531653379) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584985804) (Tr.node (17179869184, 29668016951) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520297546) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033749470) (Tr.node (17179869184, 29490947462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29555008000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89315 tailBranch85731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89317 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87524 tailBranch89316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59354404487)`. -/
def tailBranch89318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59354404487) tailBranch88421 tailBranch89317

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch89329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29847546965) (Tr.node (17179869184, 29469975886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531463570) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584659877) (Tr.node (17179869184, 29667715701) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520252691) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033695949) (Tr.node (17179869184, 29490907300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554957530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89329 tailBranch85745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89331 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87538 tailBranch89330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58929135870)`. -/
def tailBranch89332 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58929135870) tailBranch88435 tailBranch89331

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch89343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846889101) (Tr.node (17179869184, 29469915610) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531254039) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584488376) (Tr.node (17179869184, 29667455607) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520199405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033642450) (Tr.node (17179869184, 29490861030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554918110) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89343 tailBranch85759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87552 tailBranch89344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch89346 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch88449 tailBranch89345

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch89357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846231466) (Tr.node (17179869184, 29469848729) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29531064305) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584422023) (Tr.node (17179869184, 29667154548) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520154565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033615334) (Tr.node (17179869184, 29490820879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89357 tailBranch85773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87566 tailBranch89358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch89360 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch88463 tailBranch89359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch89371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29845574060) (Tr.node (17179869184, 29469781858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530874608) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584355719) (Tr.node (17179869184, 29666853578) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520109733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033588230) (Tr.node (17179869184, 29490780734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89371 tailBranch85787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87580 tailBranch89372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch89374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch88477 tailBranch89373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch89375 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch89374 tailBranch88926

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch89385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844916883) (Tr.node (17179869184, 29469708042) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530703711) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584184795) (Tr.node (17179869184, 29666508699) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29520056479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033578606) (Tr.node (17179869184, 29490746271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89385 tailBranch85801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89387 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87594 tailBranch89386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch89388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch88491 tailBranch89387

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch89389 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch89388 tailBranch88940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch89399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844177219) (Tr.node (17179869184, 29469641189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530550625) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30584118531) (Tr.node (17179869184, 29666116954) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519994084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033577606) (Tr.node (17179869184, 29490717055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89399 tailBranch85815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89401 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87608 tailBranch89400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch89402 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch88505 tailBranch89401

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch89403 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch89402 tailBranch88954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch89413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29843437813) (Tr.node (17179869184, 29469567396) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530397570) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583947958) (Tr.node (17179869184, 29665675386) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519921826) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033576396) (Tr.node (17179869184, 29490692651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89413 tailBranch85829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89415 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87622 tailBranch89414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch89416 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch88519 tailBranch89415

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch89417 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch89416 tailBranch88968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch89427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29842698664) (Tr.node (17179869184, 29469493613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530244545) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583777513) (Tr.node (17179869184, 29665233949) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519849581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033575186) (Tr.node (17179869184, 29490668251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89427 tailBranch85843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89429 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87636 tailBranch89428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch89430 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch88533 tailBranch89429

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch89431 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch89430 tailBranch88982

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch89441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841872338) (Tr.node (17179869184, 29469426787) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29530091552) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583607195) (Tr.node (17179869184, 29664842522) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519787217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033574190) (Tr.node (17179869184, 29490639050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89441 tailBranch85857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87650 tailBranch89442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch89444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch88547 tailBranch89443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch89445 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch89444 tailBranch88996

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch89455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841133673) (Tr.node (17179869184, 29469353026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529955364) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583540949) (Tr.node (17179869184, 29664401360) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519715001) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033573195) (Tr.node (17179869184, 29490609853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89455 tailBranch85871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89457 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch87664 tailBranch89456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch89458 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch88561 tailBranch89457

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch89459 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch89458 tailBranch89010

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch89469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29840307953) (Tr.node (17179869184, 29469279276) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529802437) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583370980) (Tr.node (17179869184, 29664010149) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519642798) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033572201) (Tr.node (17179869184, 29490585463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89469 tailBranch85885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch89471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch87678 tailBranch89470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89471 tailBranch88575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89024 tailBranch89472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch89483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29839482519) (Tr.node (17179869184, 29469205537) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529649540) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30583201137) (Tr.node (17179869184, 29663619053) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519570608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033571207) (Tr.node (17179869184, 29490561076) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89483 tailBranch85899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch89485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch87692 tailBranch89484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89485 tailBranch88589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89487 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89038 tailBranch89486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch89497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29838744564) (Tr.node (17179869184, 29469124527) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529513428) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30582880091) (Tr.node (17179869184, 29663228073) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519508284) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033570007) (Tr.node (17179869184, 29490531895) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89497 tailBranch85913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch89499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch87706 tailBranch89498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89499 tailBranch88603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89501 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89052 tailBranch89500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch89511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837919735) (Tr.node (17179869184, 29469035908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529360597) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30582360442) (Tr.node (17179869184, 29662787477) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519455098) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033559857) (Tr.node (17179869184, 29490497490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89511 tailBranch85927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch89513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch87720 tailBranch89512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89513 tailBranch88617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89515 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89066 tailBranch89514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch89525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837095191) (Tr.node (17179869184, 29468954921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529224537) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30581594997) (Tr.node (17179869184, 29662396712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519410323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033558656) (Tr.node (17179869184, 29490468316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89525 tailBranch85941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch89527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch87734 tailBranch89526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89527 tailBranch88631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89080 tailBranch89528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch89539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29836270933) (Tr.node (17179869184, 29468873946) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29529088504) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30580830120) (Tr.node (17179869184, 29662006063) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519365555) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033557456) (Tr.node (17179869184, 29490439148) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89539 tailBranch85955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch89541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch87748 tailBranch89540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89541 tailBranch88645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89094 tailBranch89542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch89553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29835533913) (Tr.node (17179869184, 29468785367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528968255) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30579772920) (Tr.node (17179869184, 29661565886) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519320796) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033556473) (Tr.node (17179869184, 29490404760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89553 tailBranch85969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch89555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch87762 tailBranch89554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89555 tailBranch88659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89557 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89108 tailBranch89556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch89567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834879197) (Tr.node (17179869184, 29468704413) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528832280) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30578716502) (Tr.node (17179869184, 29661073257) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519283717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033555276) (Tr.node (17179869184, 29490364727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89567 tailBranch85983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch89569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch87776 tailBranch89568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89569 tailBranch88673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89571 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89122 tailBranch89570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch89581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834142717) (Tr.node (17179869184, 29468615861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528679622) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30577321613) (Tr.node (17179869184, 29660633323) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519238976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033554079) (Tr.node (17179869184, 29490324700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89581 tailBranch85997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch89583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch87790 tailBranch89582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89583 tailBranch88687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89136 tailBranch89584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch89595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29833406491) (Tr.node (17179869184, 29468527322) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528526994) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30575927756) (Tr.node (17179869184, 29660193519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519194243) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033552883) (Tr.node (17179869184, 29490284679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89595 tailBranch86011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch89597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch87804 tailBranch89596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89597 tailBranch88701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89150 tailBranch89598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch89600 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch89375 tailBranch89599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch89609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29832670521) (Tr.node (17179869184, 29468430848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528391096) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30574873213) (Tr.node (17179869184, 29659701356) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519157181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033551907) (Tr.node (17179869184, 29490238589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89609 tailBranch86025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch89611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch87818 tailBranch89610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89612 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89611 tailBranch88715

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89164 tailBranch89612

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch89614 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch89389 tailBranch89613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch89623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831934805) (Tr.node (17179869184, 29468326101) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528270950) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30573481681) (Tr.node (17179869184, 29659209338) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519120125) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033542493) (Tr.node (17179869184, 29490198579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89623 tailBranch86039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch89625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch87832 tailBranch89624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89626 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89625 tailBranch88729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89178 tailBranch89626

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch89628 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch89403 tailBranch89627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch89637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831199343) (Tr.node (17179869184, 29468212743) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29528135110) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30571707111) (Tr.node (17179869184, 29658662083) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519090015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033516005) (Tr.node (17179869184, 29490158576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89637 tailBranch86053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch89639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch87846 tailBranch89638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89640 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89639 tailBranch88743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89192 tailBranch89640

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch89642 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch89417 tailBranch89641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch89651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29830464136) (Tr.node (17179869184, 29468099402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527999297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30569933848) (Tr.node (17179869184, 29658114989) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519059910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033489529) (Tr.node (17179869184, 29490118579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89651 tailBranch86067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch89653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch87860 tailBranch89652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89654 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89653 tailBranch88757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89206 tailBranch89654

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch89656 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch89431 tailBranch89655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch89665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829810840) (Tr.node (17179869184, 29467994698) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527863512) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30567732354) (Tr.node (17179869184, 29657623373) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519036026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033437389) (Tr.node (17179869184, 29490072520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89665 tailBranch86081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch89667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch87874 tailBranch89666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89667 tailBranch88771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89220 tailBranch89668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch89670 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch89445 tailBranch89669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch89679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829234566) (Tr.node (17179869184, 29467898286) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527743454) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30565961404) (Tr.node (17179869184, 29657184238) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29519012146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033351004) (Tr.node (17179869184, 29490019974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89679 tailBranch86095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch89681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch87888 tailBranch89680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89682 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89681 tailBranch88785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89234 tailBranch89682

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch89684 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch89459 tailBranch89683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch89693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29828581748) (Tr.node (17179869184, 29467793612) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527638150) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30564191756) (Tr.node (17179869184, 29656794597) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518982060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033221815) (Tr.node (17179869184, 29489960516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89693 tailBranch86109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch89695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch87902 tailBranch89694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89696 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89695 tailBranch88799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch89697 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch89248 tailBranch89696

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89697 tailBranch89473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch89707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827929155) (Tr.node (17179869184, 29467688954) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527532867) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30562423409) (Tr.node (17179869184, 29656405069) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518951979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30033092679) (Tr.node (17179869184, 29489901067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89707 tailBranch86123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch89709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch87916 tailBranch89708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89710 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89709 tailBranch88813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch89711 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch89262 tailBranch89710

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89712 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89711 tailBranch89487

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89600 tailBranch89712

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch89721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827195361) (Tr.node (17179869184, 29467584311) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527441360) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30561037183) (Tr.node (17179869184, 29655966351) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518928110) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032963598) (Tr.node (17179869184, 29489834284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89722 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89721 tailBranch86137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch89723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch87930 tailBranch89722

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89723 tailBranch88827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch89725 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch89276 tailBranch89724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89725 tailBranch89501

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89614 tailBranch89726

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch89735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29826461821) (Tr.node (17179869184, 29467471074) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527336122) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30559986162) (Tr.node (17179869184, 29655475550) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518898042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032877310) (Tr.node (17179869184, 29489759742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89736 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89735 tailBranch86151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch89737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch87944 tailBranch89736

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89738 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89737 tailBranch88841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch89739 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch89290 tailBranch89738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89740 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89739 tailBranch89515

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89628 tailBranch89740

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch89749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825809849) (Tr.node (17179869184, 29467366460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527244649) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30558602232) (Tr.node (17179869184, 29654984893) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518861063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032748356) (Tr.node (17179869184, 29489692978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89749 tailBranch86165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch89751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch87958 tailBranch89750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89752 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89751 tailBranch88855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch89753 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch89304 tailBranch89752

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89753 tailBranch89529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch89755 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch89642 tailBranch89754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch89763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825158102) (Tr.node (17179869184, 29467261860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527153195) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30557219315) (Tr.node (17179869184, 29654494379) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518824090) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032619457) (Tr.node (17179869184, 29489626225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89763 tailBranch86179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch89765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch87972 tailBranch89764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89766 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89765 tailBranch88869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch89767 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch89318 tailBranch89766

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89768 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89767 tailBranch89543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch89769 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch89656 tailBranch89768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89769 tailBranch89713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch89777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824583013) (Tr.node (17179869184, 29467148674) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29527061759) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30555458918) (Tr.node (17179869184, 29654056131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518779497) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032439442) (Tr.node (17179869184, 29489566817) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89777 tailBranch86193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch89779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch87986 tailBranch89778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89779 tailBranch88883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch89781 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch89332 tailBranch89780

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89782 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89781 tailBranch89557

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch89783 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch89670 tailBranch89782

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch89784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch89783 tailBranch89727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch89791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824079742) (Tr.node (17179869184, 29467044103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526970341) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30553276197) (Tr.node (17179869184, 29653667176) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518726575) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032199848) (Tr.node (17179869184, 29489514323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89791 tailBranch86207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch89793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch88000 tailBranch89792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89793 tailBranch88897

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch89795 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch89346 tailBranch89794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89796 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89795 tailBranch89571

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch89797 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch89684 tailBranch89796

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch89798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch89797 tailBranch89741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch89799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch89798 tailBranch89770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch89805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29823505075) (Tr.node (17179869184, 29466947804) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526891704) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30551518082) (Tr.node (17179869184, 29653229199) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518673661) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30032019961) (Tr.node (17179869184, 29489468315) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89806 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89805 tailBranch86221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch89807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch88014 tailBranch89806

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89807 tailBranch88911

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch89809 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch89360 tailBranch89808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch89810 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch89809 tailBranch89585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89810 tailBranch89698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89755 tailBranch89811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89784 tailBranch89812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch89814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch89799 tailBranch89813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch89819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822930606) (Tr.node (17179869184, 29466851518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526813082) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30549761251) (Tr.node (17179869184, 29652791350) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518620758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30031840148) (Tr.node (17179869184, 29489422314) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch89833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822280116) (Tr.node (17179869184, 29466746994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526746270) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30548005703) (Tr.node (17179869184, 29652402709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518558822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30031600908) (Tr.node (17179869184, 29489376320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch89847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821706017) (Tr.node (17179869184, 29466642485) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526667683) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30546627289) (Tr.node (17179869184, 29651965131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518505936) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30031361768) (Tr.node (17179869184, 29489336379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch89861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821132116) (Tr.node (17179869184, 29466546238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526576371) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30544874592) (Tr.node (17179869184, 29651475747) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518461383) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30031182135) (Tr.node (17179869184, 29489290400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch89875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29820558412) (Tr.node (17179869184, 29466450005) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526485077) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30543123171) (Tr.node (17179869184, 29650986506) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518416839) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30031002576) (Tr.node (17179869184, 29489244428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch89889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819908897) (Tr.node (17179869184, 29466345543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526406532) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30541747255) (Tr.node (17179869184, 29650442626) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518363986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30030763788) (Tr.node (17179869184, 29489204503) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch89903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819335562) (Tr.node (17179869184, 29466232518) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526339774) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30540701143) (Tr.node (17179869184, 29649953655) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518319456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30030457403) (Tr.node (17179869184, 29489158547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch89917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818833608) (Tr.node (17179869184, 29466119509) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526273029) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30539655792) (Tr.node (17179869184, 29649516642) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518282535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30030075072) (Tr.node (17179869184, 29489106136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch89931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818331828) (Tr.node (17179869184, 29466006516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526206297) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30538611201) (Tr.node (17179869184, 29649079758) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518245621) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30029692901) (Tr.node (17179869184, 29489053734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch89945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817896596) (Tr.node (17179869184, 29465902111) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526139578) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30537567368) (Tr.node (17179869184, 29648643000) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518201119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30029310889) (Tr.node (17179869184, 29489007796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch89959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817395183) (Tr.node (17179869184, 29465789151) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526083671) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30536806652) (Tr.node (17179869184, 29648255200) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518148323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30029004924) (Tr.node (17179869184, 29488961866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch89973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816822957) (Tr.node (17179869184, 29465676208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29526016982) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30535764553) (Tr.node (17179869184, 29647818712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518095537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30028699086) (Tr.node (17179869184, 29488921972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch89987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816250927) (Tr.node (17179869184, 29465563281) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525950307) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30534723209) (Tr.node (17179869184, 29647382351) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29518042760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30028393375) (Tr.node (17179869184, 29488882084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch90001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815603515) (Tr.node (17179869184, 29465441471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525894429) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30533963769) (Tr.node (17179869184, 29646946118) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517998286) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30028012098) (Tr.node (17179869184, 29488836177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch90015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815031852) (Tr.node (17179869184, 29465328575) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525848393) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30532924150) (Tr.node (17179869184, 29646510012) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517945531) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30027546990) (Tr.node (17179869184, 29488796300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch90029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29814384910) (Tr.node (17179869184, 29465206801) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525811243) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30531560952) (Tr.node (17179869184, 29646022463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517901072) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30027165996) (Tr.node (17179869184, 29488762028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch90043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813738189) (Tr.node (17179869184, 29465085045) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525774100) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30530198738) (Tr.node (17179869184, 29645535056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517856620) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30026785161) (Tr.node (17179869184, 29488727760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch90057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813167063) (Tr.node (17179869184, 29464972194) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525744884) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30528470277) (Tr.node (17179869184, 29645099302) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517812177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30026320705) (Tr.node (17179869184, 29488698670) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch90071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29812520811) (Tr.node (17179869184, 29464859360) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525707758) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30526743062) (Tr.node (17179869184, 29644712281) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517759465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30025764416) (Tr.node (17179869184, 29488674332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch90085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811950051) (Tr.node (17179869184, 29464737658) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525661777) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30524607275) (Tr.node (17179869184, 29644371078) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517715037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30025108102) (Tr.node (17179869184, 29488649997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch90099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811379486) (Tr.node (17179869184, 29464615974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525615806) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30522473026) (Tr.node (17179869184, 29644029974) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517670617) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30024452060) (Tr.node (17179869184, 29488625666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch90113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810809116) (Tr.node (17179869184, 29464485092) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525578699) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30519888217) (Tr.node (17179869184, 29643643318) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517617936) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30023896383) (Tr.node (17179869184, 29488605660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch90127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810309409) (Tr.node (17179869184, 29464363441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525549504) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30517756728) (Tr.node (17179869184, 29643256774) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517573531) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30023240928) (Tr.node (17179869184, 29488581337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch90141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809739453) (Tr.node (17179869184, 29464250680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525520314) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30515175975) (Tr.node (17179869184, 29642821882) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517536691) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30022685672) (Tr.node (17179869184, 29488561336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch90155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809169693) (Tr.node (17179869184, 29464137936) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525491131) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30512597074) (Tr.node (17179869184, 29642387116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517499858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30022130645) (Tr.node (17179869184, 29488541339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch90169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808670450) (Tr.node (17179869184, 29464025208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525461953) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30509527437) (Tr.node (17179869184, 29642000882) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517455480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30021476089) (Tr.node (17179869184, 29488517029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553194978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch90183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808101103) (Tr.node (17179869184, 29463903630) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525439729) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30506951898) (Tr.node (17179869184, 29641566383) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517411110) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30020921482) (Tr.node (17179869184, 29488497036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553133527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch90197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807602178) (Tr.node (17179869184, 29463772871) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525410565) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30504378204) (Tr.node (17179869184, 29641080809) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517366748) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30020458475) (Tr.node (17179869184, 29488480939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553084104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch90211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807103424) (Tr.node (17179869184, 29463642130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525381407) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30501806354) (Tr.node (17179869184, 29640595376) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517322394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30019995659) (Tr.node (17179869184, 29488464844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29553034692) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch90225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806670357) (Tr.node (17179869184, 29463511407) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525344372) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30498746603) (Tr.node (17179869184, 29640161227) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517269804) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30019533035) (Tr.node (17179869184, 29488448752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552995991) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch90239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806237437) (Tr.node (17179869184, 29463389894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525315224) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30496178095) (Tr.node (17179869184, 29639676091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517225465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30018979462) (Tr.node (17179869184, 29488436130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552966689) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch90253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805865488) (Tr.node (17179869184, 29463277253) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525293016) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30494057263) (Tr.node (17179869184, 29639191095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517188669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30018326868) (Tr.node (17179869184, 29488420043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552945478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch90267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805493666) (Tr.node (17179869184, 29463164627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525270813) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30491937945) (Tr.node (17179869184, 29638706241) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517151881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30017674544) (Tr.node (17179869184, 29488403958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552924272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch90281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805061231) (Tr.node (17179869184, 29463060531) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525241685) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30489375601) (Tr.node (17179869184, 29638272552) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517107569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30017022489) (Tr.node (17179869184, 29488383992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552903070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch90295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29804563656) (Tr.node (17179869184, 29462964627) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525212563) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30486328936) (Tr.node (17179869184, 29637838988) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517055036) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30016469710) (Tr.node (17179869184, 29488359726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552888647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch90309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803996421) (Tr.node (17179869184, 29462876577) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525190370) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30482756833) (Tr.node (17179869184, 29637453683) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29517002513) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30016007943) (Tr.node (17179869184, 29488339765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552874227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch90323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803429379) (Tr.node (17179869184, 29462788539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525168182) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30479187272) (Tr.node (17179869184, 29637068490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516950000) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30015546366) (Tr.node (17179869184, 29488319807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552859810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch90337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802932266) (Tr.node (17179869184, 29462708016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525139080) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30475052154) (Tr.node (17179869184, 29636635332) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516905716) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30015167488) (Tr.node (17179869184, 29488299852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552845396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch90351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802500438) (Tr.node (17179869184, 29462627504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525116900) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30471487280) (Tr.node (17179869184, 29636250348) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516853223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30014788766) (Tr.node (17179869184, 29488275603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552836449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch90365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802068757) (Tr.node (17179869184, 29462539506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525100700) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30468449644) (Tr.node (17179869184, 29635817455) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516808954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30014327829) (Tr.node (17179869184, 29488255654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552831671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch90379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801637222) (Tr.node (17179869184, 29462451521) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525084503) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30465414163) (Tr.node (17179869184, 29635384687) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516764692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30013867082) (Tr.node (17179869184, 29488235708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552826894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch90393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801140852) (Tr.node (17179869184, 29462371041) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525073345) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30462862419) (Tr.node (17179869184, 29635000010) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516727948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30013488763) (Tr.node (17179869184, 29488211471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552817956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch90407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800575160) (Tr.node (17179869184, 29462283082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525066288) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30459831599) (Tr.node (17179869184, 29634567507) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516683704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30013184696) (Tr.node (17179869184, 29488182528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552809019) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch90421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800079104) (Tr.node (17179869184, 29462187313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525059233) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30456281281) (Tr.node (17179869184, 29634084405) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516646972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30012946727) (Tr.node (17179869184, 29488148462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552794634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch90435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799583217) (Tr.node (17179869184, 29462091558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525052179) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30452733477) (Tr.node (17179869184, 29633601444) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516610247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30012708856) (Tr.node (17179869184, 29488114402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552780253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch90449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799152308) (Tr.node (17179869184, 29462003634) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525041033) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30449188182) (Tr.node (17179869184, 29633169287) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516566029) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30012405220) (Tr.node (17179869184, 29488085470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552771320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch90463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798721544) (Tr.node (17179869184, 29461907907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525029889) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30446164872) (Tr.node (17179869184, 29632785085) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516513628) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30012027869) (Tr.node (17179869184, 29488056543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552766544) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch90477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798351119) (Tr.node (17179869184, 29461812193) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525022838) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30442624968) (Tr.node (17179869184, 29632445993) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516469426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30011650671) (Tr.node (17179869184, 29488032324) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552764633) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch90491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797980818) (Tr.node (17179869184, 29461716493) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525015788) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30439087563) (Tr.node (17179869184, 29632107000) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516425231) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30011273629) (Tr.node (17179869184, 29488008108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552762722) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch90505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797550535) (Tr.node (17179869184, 29461612666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29525004653) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30434994455) (Tr.node (17179869184, 29631768104) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516372862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30010815074) (Tr.node (17179869184, 29487988180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552760811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch90519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797055813) (Tr.node (17179869184, 29461508853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524997605) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30430305992) (Tr.node (17179869184, 29631384386) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516328682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30010438308) (Tr.node (17179869184, 29487963972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552756041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch90533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29796492207) (Tr.node (17179869184, 29461413191) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524993714) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30426218245) (Tr.node (17179869184, 29631045673) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516276333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30010135247) (Tr.node (17179869184, 29487944050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552751273) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch90547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795928791) (Tr.node (17179869184, 29461317543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524989823) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30422133375) (Tr.node (17179869184, 29630707058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516223994) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30009832310) (Tr.node (17179869184, 29487924130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552746505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch90561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795292103) (Tr.node (17179869184, 29461229709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524982781) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30418051379) (Tr.node (17179869184, 29630410595) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516171664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30009456070) (Tr.node (17179869184, 29487908076) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552737599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch90575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794729044) (Tr.node (17179869184, 29461149354) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524971662) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30413972253) (Tr.node (17179869184, 29630153461) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516127512) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30009153353) (Tr.node (17179869184, 29487895470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552732833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch90589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794235046) (Tr.node (17179869184, 29461061546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524955541) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30410449608) (Tr.node (17179869184, 29629932838) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516090841) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30008777451) (Tr.node (17179869184, 29487882866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552723932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch90603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793741214) (Tr.node (17179869184, 29460973750) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524939423) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30406929435) (Tr.node (17179869184, 29629712279) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516054176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30008401704) (Tr.node (17179869184, 29487870264) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552715034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch90617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793247549) (Tr.node (17179869184, 29460878176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524928309) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30403411732) (Tr.node (17179869184, 29629455388) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516024293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30008099300) (Tr.node (17179869184, 29487860690) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552710269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch90631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792818300) (Tr.node (17179869184, 29460790404) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524912199) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30400407609) (Tr.node (17179869184, 29629198572) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29516000497) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30007797020) (Tr.node (17179869184, 29487848092) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552701375) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch90645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792324990) (Tr.node (17179869184, 29460694858) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524901088) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30397875926) (Tr.node (17179869184, 29628941829) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515982094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30007421796) (Tr.node (17179869184, 29487832056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552696612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch90659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791831847) (Tr.node (17179869184, 29460599325) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524889980) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30395346015) (Tr.node (17179869184, 29628685161) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515963695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30007046724) (Tr.node (17179869184, 29487816023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552691850) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch90673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791402990) (Tr.node (17179869184, 29460511588) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524878874) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30393246985) (Tr.node (17179869184, 29628464878) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515945298) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30006744757) (Tr.node (17179869184, 29487796139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552689937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch90687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791033894) (Tr.node (17179869184, 29460431314) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524871837) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30390720925) (Tr.node (17179869184, 29628278184) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515926905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30006370022) (Tr.node (17179869184, 29487776259) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552689596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch90701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790605347) (Tr.node (17179869184, 29460358168) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524867943) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30388196630) (Tr.node (17179869184, 29628091543) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515913206) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30006068273) (Tr.node (17179869184, 29487752117) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552687684) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch90715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790176944) (Tr.node (17179869184, 29460285033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524864050) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30385674096) (Tr.node (17179869184, 29627904955) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515899510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30005766647) (Tr.node (17179869184, 29487727979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552685773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch90729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789684743) (Tr.node (17179869184, 29460211907) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524857019) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30383580070) (Tr.node (17179869184, 29627718421) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515889815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30005465144) (Tr.node (17179869184, 29487699170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552681020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch90743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789192708) (Tr.node (17179869184, 29460145574) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524853127) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30381874177) (Tr.node (17179869184, 29627498495) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515876124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30005228577) (Tr.node (17179869184, 29487665277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552672155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch90757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788632541) (Tr.node (17179869184, 29460085699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524851453) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30380516212) (Tr.node (17179869184, 29627278632) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515866432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30004927347) (Tr.node (17179869184, 29487636475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552657908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch90771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788072563) (Tr.node (17179869184, 29460025833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849779) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30379159191) (Tr.node (17179869184, 29627058832) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515856741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30004626239) (Tr.node (17179869184, 29487607678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552643664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch90785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787580979) (Tr.node (17179869184, 29459959529) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849399) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30377457368) (Tr.node (17179869184, 29626872485) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515843060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30004389911) (Tr.node (17179869184, 29487583555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552629424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch90799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787153296) (Tr.node (17179869184, 29459899679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849020) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30375372311) (Tr.node (17179869184, 29626652821) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515824703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30004210483) (Tr.node (17179869184, 29487554768) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552620563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch90813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786725756) (Tr.node (17179869184, 29459845950) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849017) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30373672598) (Tr.node (17179869184, 29626397124) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515806348) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30004080093) (Tr.node (17179869184, 29487530651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552615811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch90827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786298360) (Tr.node (17179869184, 29459792229) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849013) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30371974066) (Tr.node (17179869184, 29626141500) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515787998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30003949757) (Tr.node (17179869184, 29487506539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552611059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch90841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785930301) (Tr.node (17179869184, 29459744296) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524849009) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30369893907) (Tr.node (17179869184, 29625847152) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515769650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30003770590) (Tr.node (17179869184, 29487482430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552602206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch90855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785617109) (Tr.node (17179869184, 29459696369) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848463) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30368197478) (Tr.node (17179869184, 29625591664) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515745949) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30003591495) (Tr.node (17179869184, 29487453662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552587990) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch90869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785304023) (Tr.node (17179869184, 29459648449) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848459) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30366845237) (Tr.node (17179869184, 29625372265) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515716212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30003355914) (Tr.node (17179869184, 29487419825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552579140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch90883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784991042) (Tr.node (17179869184, 29459600536) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848455) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30365493933) (Tr.node (17179869184, 29625152929) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515686480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30003120427) (Tr.node (17179869184, 29487385994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552570292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch90897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784728405) (Tr.node (17179869184, 29459546856) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848078) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30364143563) (Tr.node (17179869184, 29624897681) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515650034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002941508) (Tr.node (17179869184, 29487346687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552556087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch90911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784511670) (Tr.node (17179869184, 29459498956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848074) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30363097187) (Tr.node (17179869184, 29624603824) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515620312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002811361) (Tr.node (17179869184, 29487307385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552541886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch90925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784336407) (Tr.node (17179869184, 29459445292) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848070) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30362315753) (Tr.node (17179869184, 29624348712) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515583880) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002722211) (Tr.node (17179869184, 29487262200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552521072) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch90939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784161202) (Tr.node (17179869184, 29459391636) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524848066) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30361534858) (Tr.node (17179869184, 29624093673) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515547454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002633097) (Tr.node (17179869184, 29487217022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552500263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch90953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783944715) (Tr.node (17179869184, 29459343754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847689) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30360754502) (Tr.node (17179869184, 29623800090) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515503642) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002503144) (Tr.node (17179869184, 29487165555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552471589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch90967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783769614) (Tr.node (17179869184, 29459301317) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847686) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30359974684) (Tr.node (17179869184, 29623465278) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515467228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002414087) (Tr.node (17179869184, 29487114096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552450788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch90981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783631490) (Tr.node (17179869184, 29459258886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524847142) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30359420019) (Tr.node (17179869184, 29623171852) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515430821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002325067) (Tr.node (17179869184, 29487055941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552422128) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch90995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783493413) (Tr.node (17179869184, 29459216462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29524846599) .nil .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184,
    30358865737) (Tr.node (17179869184, 29622878510) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29515394420) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    30002236082) (Tr.node (17179869184, 29486997796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29552393475) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
