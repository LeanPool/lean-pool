/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie014
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie015
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75009 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73216 tailBranch75008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58511670788)`. -/
def tailBranch75010 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58511670788) tailBranch74113 tailBranch75009

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch75021 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29846231466) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520154565) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033615334) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554867666) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75022 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75021 tailBranch71437

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75023 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73230 tailBranch75022

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58509024506)`. -/
def tailBranch75024 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58509024506) tailBranch74127 tailBranch75023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch75035 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29845574060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520109733) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033588230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554817233) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75036 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75035 tailBranch71451

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75037 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73244 tailBranch75036

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58506425063)`. -/
def tailBranch75038 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58506425063) tailBranch74141 tailBranch75037

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch75049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844916883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29520056479) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033578606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554754429) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75049 tailBranch71465

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75051 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73258 tailBranch75050

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 58248709796)`. -/
def tailBranch75052 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 58248709796) tailBranch74155 tailBranch75051

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch75063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29844177219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519994084) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033577606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554691640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75063 tailBranch71479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73272 tailBranch75064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 57152162210)`. -/
def tailBranch75066 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 57152162210) tailBranch74169 tailBranch75065

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch75077 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29843437813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519921826) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033576396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554641236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75077 tailBranch71493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73286 tailBranch75078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56893903635)`. -/
def tailBranch75080 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56893903635) tailBranch74183 tailBranch75079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch75091 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29842698664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519849581) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033575186) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554590843) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75092 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75091 tailBranch71507

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73300 tailBranch75092

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639913992)`. -/
def tailBranch75094 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639913992) tailBranch74197 tailBranch75093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch75105 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841872338) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519787217) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033574190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554551467) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75106 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75105 tailBranch71521

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75107 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73314 tailBranch75106

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56639893876)`. -/
def tailBranch75108 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56639893876) tailBranch74211 tailBranch75107

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch75119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29841133673) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519715001) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033573195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554521746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75119 tailBranch71535

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch73328 tailBranch75120

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56401969326)`. -/
def tailBranch75122 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56401969326) tailBranch74225 tailBranch75121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch75133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29840307953) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519642798) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033572201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554500322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75133 tailBranch71549

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 56167791775)`. -/
def tailBranch75135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 56167791775) tailBranch73342 tailBranch75134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75136 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75135 tailBranch74239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch75147 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29839482519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519570608) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033571207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554478902) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75147 tailBranch71563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55937245030)`. -/
def tailBranch75149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55937245030) tailBranch73356 tailBranch75148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75149 tailBranch74253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch75161 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29838744564) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519508284) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033570007) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554464418) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75162 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75161 tailBranch71577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 55062831137)`. -/
def tailBranch75163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 55062831137) tailBranch73370 tailBranch75162

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75163 tailBranch74267

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch75175 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837919735) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519455098) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033559857) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554449937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75176 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75175 tailBranch71591

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54832648480)`. -/
def tailBranch75177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54832648480) tailBranch73384 tailBranch75176

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75177 tailBranch74281

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch75189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29837095191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519410323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033558656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554435459) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75190 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75189 tailBranch71605

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54831211280)`. -/
def tailBranch75191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54831211280) tailBranch73398 tailBranch75190

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75192 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75191 tailBranch74295

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch75203 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29836270933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519365555) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033557456) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554420985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75204 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75203 tailBranch71619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54829795061)`. -/
def tailBranch75205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54829795061) tailBranch73412 tailBranch75204

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75206 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75205 tailBranch74309

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch75217 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29835533913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519320796) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033556473) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554399596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75217 tailBranch71633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54621143406)`. -/
def tailBranch75219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54621143406) tailBranch73426 tailBranch75218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75220 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75219 tailBranch74323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch75231 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834879197) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519283717) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033555276) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554385127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75232 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75231 tailBranch71647

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54619290608)`. -/
def tailBranch75233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54619290608) tailBranch73440 tailBranch75232

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75234 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75233 tailBranch74337

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch75245 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29834142717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519238976) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033554079) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554363749) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75246 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75245 tailBranch71661

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54490319955)`. -/
def tailBranch75247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54490319955) tailBranch73454 tailBranch75246

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75247 tailBranch74351

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch75259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29833406491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519194243) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033552883) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554342377) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75259 tailBranch71675

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 54363128265)`. -/
def tailBranch75261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 54363128265) tailBranch73468 tailBranch75260

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75262 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75261 tailBranch74365

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch75273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29832670521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519157181) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033551907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554321009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75273 tailBranch71689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53815961573)`. -/
def tailBranch75275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53815961573) tailBranch73482 tailBranch75274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75276 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75275 tailBranch74379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch75287 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831934805) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519120125) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033542493) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554306549) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75287 tailBranch71703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53688516837)`. -/
def tailBranch75289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53688516837) tailBranch73496 tailBranch75288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75289 tailBranch74393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch75301 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29831199343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519090015) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033516005) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554297649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75302 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75301 tailBranch71717

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53562760162)`. -/
def tailBranch75303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53562760162) tailBranch73510 tailBranch75302

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75303 tailBranch74407

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch75315 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29830464136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519059910) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033489529) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554288752) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75316 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75315 tailBranch71731

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438647411)`. -/
def tailBranch75317 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438647411) tailBranch73524 tailBranch75316

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75317 tailBranch74421

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch75329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829810840) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519036026) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033437389) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554284068) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75329 tailBranch71745

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53438612564)`. -/
def tailBranch75331 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53438612564) tailBranch73538 tailBranch75330

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75332 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75331 tailBranch74435

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch75343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29829234566) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29519012146) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033351004) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554275176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75343 tailBranch71759

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 53320795053)`. -/
def tailBranch75345 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 53320795053) tailBranch73552 tailBranch75344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75346 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75345 tailBranch74449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch75357 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29828581748) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518982060) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033221815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554260739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75357 tailBranch71773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52853490187)`. -/
def tailBranch75359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52853490187) tailBranch73566 tailBranch75358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75359 tailBranch74463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch75371 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827929155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518951979) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30033092679) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554246305) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75372 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75371 tailBranch71787

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 52391990500)`. -/
def tailBranch75373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 52391990500) tailBranch73580 tailBranch75372

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75373 tailBranch74477

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch75375 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch74926 tailBranch75374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch75385 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29827195361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518928110) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032963598) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554224996) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75386 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75385 tailBranch71801

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51936153529)`. -/
def tailBranch75387 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51936153529) tailBranch73594 tailBranch75386

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75387 tailBranch74491

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch75389 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch74940 tailBranch75388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch75399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29826461821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518898042) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032877310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554195482) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75400 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75399 tailBranch71815

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51815659838)`. -/
def tailBranch75401 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51815659838) tailBranch73608 tailBranch75400

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75402 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75401 tailBranch74505

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch75403 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch74954 tailBranch75402

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch75413 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825809849) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518861063) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032748356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554174181) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75414 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75413 tailBranch71829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 51375901540)`. -/
def tailBranch75415 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 51375901540) tailBranch73622 tailBranch75414

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75416 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75415 tailBranch74519

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch75417 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch74968 tailBranch75416

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch75427 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29825158102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518824090) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032619457) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554152885) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75427 tailBranch71843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50941347603)`. -/
def tailBranch75429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50941347603) tailBranch73636 tailBranch75428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75430 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75429 tailBranch74533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 53003185156)`. -/
def tailBranch75431 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 53003185156) tailBranch74982 tailBranch75430

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch75441 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824583013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518779497) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032439442) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554131594) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75442 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75441 tailBranch71857

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50819982877)`. -/
def tailBranch75443 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50819982877) tailBranch73650 tailBranch75442

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75444 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75443 tailBranch74547

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 52990200922)`. -/
def tailBranch75445 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 52990200922) tailBranch74996 tailBranch75444

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch75455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29824079742) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526970341) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184, 29653667176) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518726575) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032199848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554102113) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75456 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75455 tailBranch71871

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50817983282)`. -/
def tailBranch75457 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50817983282) tailBranch73664 tailBranch75456

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75457 tailBranch74561

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50669042356)`. -/
def tailBranch75459 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50669042356) tailBranch75010 tailBranch75458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch75469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29823505075) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526891704) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184, 29653229199) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518673661) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30032019961) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554080829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75470 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75469 tailBranch71885

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50754478517)`. -/
def tailBranch75471 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50754478517) tailBranch73678 tailBranch75470

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75472 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75471 tailBranch74575

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50667487166)`. -/
def tailBranch75473 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50667487166) tailBranch75024 tailBranch75472

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch75483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822930606) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526813082) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184, 29652791350) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518620758) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031840148) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554059551) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75483 tailBranch71899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50691691336)`. -/
def tailBranch75485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50691691336) tailBranch73692 tailBranch75484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75486 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75485 tailBranch74589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50665995471)`. -/
def tailBranch75487 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50665995471) tailBranch75038 tailBranch75486

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch75497 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29822280116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526746270) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184, 29652402709) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518558822) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031600908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554030093) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75497 tailBranch71913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50690294537)`. -/
def tailBranch75499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50690294537) tailBranch73706 tailBranch75498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75500 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75499 tailBranch74603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 50664562289)`. -/
def tailBranch75501 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 50664562289) tailBranch75052 tailBranch75500

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch75511 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821706017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526667683) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184, 29651965131) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518505936) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031361768) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554008823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75512 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75511 tailBranch71927

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50688913173)`. -/
def tailBranch75513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50688913173) tailBranch73720 tailBranch75512

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75513 tailBranch74617

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 49133022635)`. -/
def tailBranch75515 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 49133022635) tailBranch75066 tailBranch75514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch75525 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29821132116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526576371) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184, 29651475747) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518461383) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031182135) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553994406) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75526 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75525 tailBranch71941

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50631215612)`. -/
def tailBranch75527 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50631215612) tailBranch73734 tailBranch75526

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75527 tailBranch74631

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 47657187841)`. -/
def tailBranch75529 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 47657187841) tailBranch75080 tailBranch75528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch75539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29820558412) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526485077) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184, 29650986506) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518416839) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30031002576) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553979993) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75539 tailBranch71955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50574141820)`. -/
def tailBranch75541 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50574141820) tailBranch73748 tailBranch75540

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75542 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75541 tailBranch74645

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46233147546)`. -/
def tailBranch75543 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46233147546) tailBranch75094 tailBranch75542

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch75553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819908897) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526406532) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184, 29650442626) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518363986) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030763788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553958741) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75553 tailBranch71969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 50318197363)`. -/
def tailBranch75555 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 50318197363) tailBranch73762 tailBranch75554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75556 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75555 tailBranch74659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 46225086814)`. -/
def tailBranch75557 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 46225086814) tailBranch75108 tailBranch75556

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch75567 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29819335562) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526339774) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184, 29649953655) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518319456) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030457403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553937492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75567 tailBranch71983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 49729520818)`. -/
def tailBranch75569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 49729520818) tailBranch73776 tailBranch75568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75569 tailBranch74673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 45338791172)`. -/
def tailBranch75571 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 45338791172) tailBranch75122 tailBranch75570

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch75581 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818833608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526273029) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184, 29649516642) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518282535) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30030075072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553908088) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75582 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75581 tailBranch71997

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 48682784597)`. -/
def tailBranch75583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 48682784597) tailBranch73790 tailBranch75582

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 41702404677)`. -/
def tailBranch75584 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 41702404677) tailBranch75583 tailBranch74687

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75584 tailBranch75136

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch75595 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29818331828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526206297) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184, 29649079758) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518245621) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029692901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553878691) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75596 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75595 tailBranch72011

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47646895579)`. -/
def tailBranch75597 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47646895579) tailBranch73804 tailBranch75596

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 38177924936)`. -/
def tailBranch75598 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 38177924936) tailBranch75597 tailBranch74701

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75598 tailBranch75150

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75375 tailBranch75599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch75609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817896596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526139578) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184, 29648643000) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518201119) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029310889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553857454) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75610 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75609 tailBranch72025

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 47068293000)`. -/
def tailBranch75611 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 47068293000) tailBranch73818 tailBranch75610

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37264160492)`. -/
def tailBranch75612 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37264160492) tailBranch75611 tailBranch74715

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75612 tailBranch75164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75389 tailBranch75613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch75623 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29817395183) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526083671) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184, 29648255200) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518148323) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30029004924) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553836221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75624 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75623 tailBranch72039

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 46495564660)`. -/
def tailBranch75625 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 46495564660) tailBranch73832 tailBranch75624

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 37256474546)`. -/
def tailBranch75626 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 37256474546) tailBranch75625 tailBranch74729

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75627 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75626 tailBranch75178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75403 tailBranch75627

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch75637 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816822957) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29526016982) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184, 29647818712) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518095537) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028699086) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553806848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75637 tailBranch72053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45928592482)`. -/
def tailBranch75639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45928592482) tailBranch73846 tailBranch75638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36721125082)`. -/
def tailBranch75640 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36721125082) tailBranch75639 tailBranch74743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75641 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75640 tailBranch75192

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75642 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75417 tailBranch75641

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch75651 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29816250927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525950307) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184, 29647382351) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29518042760) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028393375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553777481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75652 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75651 tailBranch72067

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45367261911)`. -/
def tailBranch75653 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45367261911) tailBranch73860 tailBranch75652

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36200444588)`. -/
def tailBranch75654 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36200444588) tailBranch75653 tailBranch74757

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75655 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75654 tailBranch75206

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75656 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75431 tailBranch75655

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch75665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815603515) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525894429) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184, 29646946118) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517998286) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30028012098) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553756259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75666 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75665 tailBranch72081

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45108774239)`. -/
def tailBranch75667 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45108774239) tailBranch73874 tailBranch75666

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 36198758414)`. -/
def tailBranch75668 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 36198758414) tailBranch75667 tailBranch74771

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75669 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75668 tailBranch75220

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75670 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75445 tailBranch75669

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch75679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29815031852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525848393) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184, 29646510012) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517945531) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30027546990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553726907) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75680 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75679 tailBranch72095

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45034626924)`. -/
def tailBranch75681 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45034626924) tailBranch73888 tailBranch75680

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 35732226025)`. -/
def tailBranch75682 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 35732226025) tailBranch75681 tailBranch74785

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75682 tailBranch75234

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75684 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75459 tailBranch75683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch75693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29814384910) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525811243) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184, 29646022463) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517901072) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30027165996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553697562) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75693 tailBranch72109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45032967219)`. -/
def tailBranch75695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45032967219) tailBranch73902 tailBranch75694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 67708721175)`. -/
def tailBranch75696 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 67708721175) tailBranch75695 tailBranch74799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75697 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75696 tailBranch75248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110219816452)`. -/
def tailBranch75698 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110219816452) tailBranch75473 tailBranch75697

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch75707 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813738189) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525774100) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184, 29645535056) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517856620) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30026785161) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553668223) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75708 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75707 tailBranch72123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 45031323397)`. -/
def tailBranch75709 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 45031323397) tailBranch73916 tailBranch75708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 64045733940)`. -/
def tailBranch75710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 64045733940) tailBranch75709 tailBranch74813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75710 tailBranch75262

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109908892417)`. -/
def tailBranch75712 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109908892417) tailBranch75487 tailBranch75711

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75712 tailBranch75600

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch75721 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29813167063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525744884) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184, 29645099302) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517812177) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30026320705) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553629451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75722 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75721 tailBranch72137

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44997704789)`. -/
def tailBranch75723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44997704789) tailBranch73930 tailBranch75722

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63090765716)`. -/
def tailBranch75724 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63090765716) tailBranch75723 tailBranch74827

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75725 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75724 tailBranch75276

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 109630761389)`. -/
def tailBranch75726 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 109630761389) tailBranch75501 tailBranch75725

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75727 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75726 tailBranch75614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch75735 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29812520811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525707758) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184, 29644712281) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517759465) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30025764416) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553579939) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75736 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75735 tailBranch72151

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44996256144)`. -/
def tailBranch75737 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44996256144) tailBranch73944 tailBranch75736

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 63083626260)`. -/
def tailBranch75738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 63083626260) tailBranch75737 tailBranch74841

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75738 tailBranch75290

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923850639)`. -/
def tailBranch75740 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923850639) tailBranch75515 tailBranch75739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75740 tailBranch75628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch75749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811950051) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525661777) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184, 29644371078) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517715037) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30025108102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553530437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75749 tailBranch72165

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44964004112)`. -/
def tailBranch75751 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44964004112) tailBranch73958 tailBranch75750

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 62495028173)`. -/
def tailBranch75752 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 62495028173) tailBranch75751 tailBranch74855

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75753 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75752 tailBranch75304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86923376067)`. -/
def tailBranch75754 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86923376067) tailBranch75529 tailBranch75753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch75755 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch75754 tailBranch75642

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch75763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29811379486) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525615806) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184, 29644029974) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517670617) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30024452060) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553480947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75763 tailBranch72179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44932049338)`. -/
def tailBranch75765 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44932049338) tailBranch73972 tailBranch75764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61919658134)`. -/
def tailBranch75766 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61919658134) tailBranch75765 tailBranch74869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75767 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75766 tailBranch75318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 86922939503)`. -/
def tailBranch75768 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 86922939503) tailBranch75543 tailBranch75767

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 98112967458)`. -/
def tailBranch75769 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 98112967458) tailBranch75768 tailBranch75656

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75770 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75769 tailBranch75713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch75777 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810809116) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525578699) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184, 29643643318) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517617936) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30023896383) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553442203) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75777 tailBranch72193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44780367088)`. -/
def tailBranch75779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44780367088) tailBranch73986 tailBranch75778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356934621)`. -/
def tailBranch75780 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356934621) tailBranch75779 tailBranch74883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75781 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75780 tailBranch75332

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch75782 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch75557 tailBranch75781

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch75783 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch75782 tailBranch75670

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch75784 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch75783 tailBranch75727

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch75791 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29810309409) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525549504) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184, 29643256774) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517573531) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30023240928) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553392738) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75792 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75791 tailBranch72207

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44424736831)`. -/
def tailBranch75793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44424736831) tailBranch74000 tailBranch75792

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch75794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch75793 tailBranch74897

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75794 tailBranch75346

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch75796 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch75571 tailBranch75795

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch75797 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch75796 tailBranch75684

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch75798 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch75797 tailBranch75741

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch75799 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch75798 tailBranch75770

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch75805 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809739453) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525520314) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184, 29642821882) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517536691) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30022685672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553331248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75806 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75805 tailBranch72221

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 44274327414)`. -/
def tailBranch75807 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 44274327414) tailBranch74014 tailBranch75806

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch75808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch75807 tailBranch74911

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch75809 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch75808 tailBranch75360

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75809 tailBranch75585

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75811 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75698 tailBranch75810

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75812 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75755 tailBranch75811

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75813 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75784 tailBranch75812

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch75814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch75799 tailBranch75813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch75819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29809169693) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525491131) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184, 29642387116) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517499858) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30022130645) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553269772) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch75833 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808670450) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525461953) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30509527437) (Tr.node (17179869184, 29642000882) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517455480) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30021476089) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553194978) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch75847 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29808101103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525439729) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30506951898) (Tr.node (17179869184, 29641566383) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517411110) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30020921482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553133527) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch75861 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807602178) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525410565) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30504378204) (Tr.node (17179869184, 29641080809) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517366748) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30020458475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553084104) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch75875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29807103424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525381407) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30501806354) (Tr.node (17179869184, 29640595376) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517322394) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30019995659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553034692) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch75889 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806670357) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525344372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30498746603) (Tr.node (17179869184, 29640161227) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517269804) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30019533035) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552995991) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch75903 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29806237437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525315224) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30496178095) (Tr.node (17179869184, 29639676091) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517225465) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30018979462) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552966689) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch75917 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805865488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525293016) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30494057263) (Tr.node (17179869184, 29639191095) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517188669) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30018326868) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552945478) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch75931 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805493666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525270813) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30491937945) (Tr.node (17179869184, 29638706241) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517151881) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30017674544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552924272) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch75945 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29805061231) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525241685) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30489375601) (Tr.node (17179869184, 29638272552) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517107569) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30017022489) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552903070) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch75959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29804563656) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525212563) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30486328936) (Tr.node (17179869184, 29637838988) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517055036) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30016469710) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552888647) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch75973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803996421) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525190370) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30482756833) (Tr.node (17179869184, 29637453683) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29517002513) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30016007943) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552874227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch75987 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29803429379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525168182) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30479187272) (Tr.node (17179869184, 29637068490) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516950000) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30015546366) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552859810) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch76001 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802932266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525139080) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30475052154) (Tr.node (17179869184, 29636635332) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516905716) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30015167488) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552845396) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch76015 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802500438) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525116900) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30471487280) (Tr.node (17179869184, 29636250348) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516853223) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30014788766) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552836449) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch76029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29802068757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525100700) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30468449644) (Tr.node (17179869184, 29635817455) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516808954) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30014327829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552831671) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch76043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801637222) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525084503) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30465414163) (Tr.node (17179869184, 29635384687) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516764692) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30013867082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552826894) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch76057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29801140852) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525073345) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30462862419) (Tr.node (17179869184, 29635000010) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516727948) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30013488763) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552817956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch76071 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800575160) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525066288) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30459831599) (Tr.node (17179869184, 29634567507) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516683704) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30013184696) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552809019) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch76085 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29800079104) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525059233) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30456281281) (Tr.node (17179869184, 29634084405) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516646972) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30012946727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552794634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch76099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799583217) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525052179) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30452733477) (Tr.node (17179869184, 29633601444) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516610247) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30012708856) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552780253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch76113 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29799152308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525041033) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30449188182) (Tr.node (17179869184, 29633169287) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516566029) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30012405220) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552771320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch76127 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798721544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525029889) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30446164872) (Tr.node (17179869184, 29632785085) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516513628) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30012027869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552766544) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch76141 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29798351119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525022838) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30442624968) (Tr.node (17179869184, 29632445993) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516469426) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30011650671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552764633) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch76155 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797980818) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525015788) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30439087563) (Tr.node (17179869184, 29632107000) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516425231) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30011273629) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552762722) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch76169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797550535) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29525004653) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30434994455) (Tr.node (17179869184, 29631768104) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516372862) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30010815074) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552760811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch76183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29797055813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524997605) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30430305992) (Tr.node (17179869184, 29631384386) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516328682) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30010438308) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552756041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch76197 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29796492207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524993714) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30426218245) (Tr.node (17179869184, 29631045673) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516276333) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30010135247) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552751273) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch76211 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795928791) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524989823) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30422133375) (Tr.node (17179869184, 29630707058) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516223994) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30009832310) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552746505) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch76225 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29795292103) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524982781) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30418051379) (Tr.node (17179869184, 29630410595) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516171664) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30009456070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552737599) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch76239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794729044) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524971662) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30413972253) (Tr.node (17179869184, 29630153461) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516127512) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30009153353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552732833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch76253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29794235046) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524955541) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30410449608) (Tr.node (17179869184, 29629932838) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516090841) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30008777451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552723932) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch76267 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793741214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524939423) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30406929435) (Tr.node (17179869184, 29629712279) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516054176) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30008401704) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552715034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch76281 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29793247549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524928309) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30403411732) (Tr.node (17179869184, 29629455388) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516024293) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30008099300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552710269) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch76295 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792818300) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524912199) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30400407609) (Tr.node (17179869184, 29629198572) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29516000497) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30007797020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552701375) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch76309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29792324990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524901088) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30397875926) (Tr.node (17179869184, 29628941829) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515982094) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30007421796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552696612) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch76323 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791831847) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524889980) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515963695) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30007046724) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552691850) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch76337 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791402990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524878874) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515945298) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30006744757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552689937) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch76351 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29791033894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524871837) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515926905) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30006370022) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552689596) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch76365 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790605347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524867943) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515913206) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30006068273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552687684) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch76379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29790176944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524864050) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515899510) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30005766647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552685773) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch76393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789684743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524857019) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515889815) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30005465144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552681020) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch76407 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29789192708) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524853127) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515876124) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30005228577) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552672155) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch76421 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788632541) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524851453) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515866432) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30004927347) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552657908) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch76435 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29788072563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849779) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515856741) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30004626239) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552643664) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch76449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787580979) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849399) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515843060) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30004389911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552629424) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch76463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29787153296) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849020) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515824703) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30004210483) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552620563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch76477 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786725756) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849017) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515806348) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30004080093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552615811) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch76491 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29786298360) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849013) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30371974066) (Tr.node (17179869184, 29626141500) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515787998) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30003949757) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552611059) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch76505 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785930301) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524849009) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30369893907) (Tr.node (17179869184, 29625847152) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515769650) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30003770590) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552602206) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch76519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785617109) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848463) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30368197478) (Tr.node (17179869184, 29625591664) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515745949) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30003591495) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552587990) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch76533 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29785304023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848459) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30366845237) (Tr.node (17179869184, 29625372265) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515716212) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30003355914) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552579140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch76547 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784991042) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848455) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30365493933) (Tr.node (17179869184, 29625152929) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515686480) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30003120427) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552570292) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch76561 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784728405) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848078) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30364143563) (Tr.node (17179869184, 29624897681) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515650034) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002941508) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552556087) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch76575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784511670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848074) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30363097187) (Tr.node (17179869184, 29624603824) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515620312) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002811361) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552541886) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch76589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784336407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848070) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30362315753) (Tr.node (17179869184, 29624348712) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515583880) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002722211) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552521072) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch76603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29784161202) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524848066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30361534858) (Tr.node (17179869184, 29624093673) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515547454) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002633097) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552500263) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch76617 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783944715) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847689) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30360754502) (Tr.node (17179869184, 29623800090) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515503642) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002503144) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552471589) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch76631 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783769614) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847686) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30359974684) (Tr.node (17179869184, 29623465278) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515467228) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002414087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552450788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch76645 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783631490) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524847142) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30359420019) (Tr.node (17179869184, 29623171852) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515430821) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002325067) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552422128) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch76659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783493413) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524846599) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30358865737) (Tr.node (17179869184, 29622878510) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515394420) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002236082) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552393475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch76673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783355382) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524844606) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30358497872) (Tr.node (17179869184, 29622585251) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515350644) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002106393) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552364829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch76687 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783249885) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524840253) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30357944493) (Tr.node (17179869184, 29622330585) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515306875) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30002017465) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552327080) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch76701 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783172539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524832632) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30357577019) (Tr.node (17179869184, 29622037505) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515270492) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001961608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552289340) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch76715 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783095219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524825013) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30357209797) (Tr.node (17179869184, 29621744509) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515234115) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001905773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552251608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch76729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29783041659) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524817395) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30356657837) (Tr.node (17179869184, 29621410451) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515197745) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001875317) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552222981) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch76743 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782964399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524813044) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30356106255) (Tr.node (17179869184, 29621032663) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515154012) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001819539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552202200) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch76757 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782910869) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524808694) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30355739560) (Tr.node (17179869184, 29620698782) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515117653) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001789100) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552188009) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch76771 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782857356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524804345) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30355373117) (Tr.node (17179869184, 29620364997) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515081301) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001758672) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552173821) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch76785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782803861) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524802351) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30354822945) (Tr.node (17179869184, 29620031307) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515051639) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001702985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552164966) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch76799 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782769718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524800357) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30354456890) (Tr.node (17179869184, 29619697712) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515027984) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001614491) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552160191) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch76813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782716266) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524798364) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30354237396) (Tr.node (17179869184, 29619405221) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29515009656) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001558837) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552158245) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch76827 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782662831) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524796372) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30354018052) (Tr.node (17179869184, 29619112813) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514991331) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001503205) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552156299) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch76841 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782585812) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524794379) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30353652971) (Tr.node (17179869184, 29618779527) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514967692) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001472796) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155933) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch76855 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782480927) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524792388) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30353105501) (Tr.node (17179869184, 29618487274) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514944056) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001460038) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155899) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch76869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782403950) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524788048) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30352558404) (Tr.node (17179869184, 29618233339) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514925739) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001457379) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155533) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch76883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782326999) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524783709) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30352011679) (Tr.node (17179869184, 29617979476) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514907426) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001454721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch76897 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782273618) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524781717) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30351246686) (Tr.node (17179869184, 29617761200) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514883805) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001452064) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155133) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch76911 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782220255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524779726) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30350482212) (Tr.node (17179869184, 29617507492) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514860189) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001439343) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552154768) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch76925 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782186140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524775391) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30349936330) (Tr.node (17179869184, 29617253857) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514830594) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001436685) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552152829) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch76939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782152037) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524771056) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30349390819) (Tr.node (17179869184, 29617000293) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514801005) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001434029) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552150890) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch76953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782098741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524769066) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30348628223) (Tr.node (17179869184, 29616708699) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514777399) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001433937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552148952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch76967 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782064654) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524767075) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30348083317) (Tr.node (17179869184, 29616455269) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514759099) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001428937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552148586) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch76981 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29782011401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524762745) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30347538780) (Tr.node (17179869184, 29616163853) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514740803) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001423939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552146650) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch76995 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781958165) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524758415) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30346994612) (Tr.node (17179869184, 29615872519) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514722510) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001418944) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552144714) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch77009 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781924101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524750848) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30346234557) (Tr.node (17179869184, 29615581267) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514708844) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001401610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552139971) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch77023 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781870908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524746519) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30345222996) (Tr.node (17179869184, 29615328093) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514699130) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001384283) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552135230) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch77037 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781817732) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524744529) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30344463811) (Tr.node (17179869184, 29615110311) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514689417) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001379286) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552126451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch77051 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781764574) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524742539) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30343705138) (Tr.node (17179869184, 29614892590) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514679707) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001374291) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552117674) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch77065 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781730539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524741990) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30343162139) (Tr.node (17179869184, 29614707561) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514669998) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001374195) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552112935) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch77079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781677423) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524740002) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30342404646) (Tr.node (17179869184, 29614552550) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514656347) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001371594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552108196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch77093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781601014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524738013) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30341862246) (Tr.node (17179869184, 29614424888) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514638086) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001371498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552106259) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch77107 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781524632) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524736026) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30341320212) (Tr.node (17179869184, 29614297261) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514619828) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001371403) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552104322) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch77121 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781420772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524735476) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30340778542) (Tr.node (17179869184, 29614194303) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514606183) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001366435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552102386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch77135 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781344431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734927) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30340023557) (Tr.node (17179869184, 29614066756) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514587932) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001366339) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552097654) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch77149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781240650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734921) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30339482484) (Tr.node (17179869184, 29613963850) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514564410) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001366243) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552095718) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch77163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781136903) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734916) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338941774) (Tr.node (17179869184, 29613860974) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514540891) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001366147) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552093783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch77177 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29781033190) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524734367) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338578984) (Tr.node (17179869184, 29613758126) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514511437) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001361198) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552089055) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch77191 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780897898) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524732385) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338358564) (Tr.node (17179869184, 29613677241) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514481989) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001361101) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552087120) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch77205 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780794244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524730402) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338245105) (Tr.node (17179869184, 29613615675) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514445942) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001356159) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552085186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch77219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780690624) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524728420) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338131722) (Tr.node (17179869184, 29613554125) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514409902) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001351219) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552083251) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch77233 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780614401) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524724116) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338089950) (Tr.node (17179869184, 29613509245) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514373868) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001334141) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552078530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch77247 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780561363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524722134) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338048207) (Tr.node (17179869184, 29613447735) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514330578) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001297647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552069802) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch77261 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780527306) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524721585) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338042982) (Tr.node (17179869184, 29613366994) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514294556) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001234477) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552055845) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch77275 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780493261) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524721036) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30338037761) (Tr.node (17179869184, 29613286275) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514258541) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001171332) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552041892) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch77289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780459226) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524719056) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337996173) (Tr.node (17179869184, 29613183738) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514229121) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001134863) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552033167) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch77303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) .nil .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184,
    29780406279) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29524717077) .nil .nil) .nil)))
    (Tr.node (1, 0) (Tr.node (17179869184, 30337990946) (Tr.node (17179869184, 29613081230) .nil
    .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29514193119) .nil .nil) .nil)) (Tr.node (1, 0)
    (Tr.node (17179869184, 30001117781) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552019221) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
