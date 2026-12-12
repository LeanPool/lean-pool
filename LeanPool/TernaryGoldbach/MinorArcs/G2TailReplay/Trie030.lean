/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie027
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie028
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie029
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 74016607389)`. -/
def tailBranch111029 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 74016607389) tailBranch110788 tailBranch111028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 95165047638)`. -/
def tailBranch111030 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 95165047638) tailBranch111029 tailBranch110909

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111038 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585587496) (Tr.node (17179869184, 29669702798) (Tr.node
    (17179869184, 29453342551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520499541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033833576) (Tr.node
    (17179869184, 29491155303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555302671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430861439) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129898425)`. -/
def tailBranch111039 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129898425) (Tr.node (17179869184, 31096219176) (Tr.node (17179869184,
    30146142696) (Tr.node (17179869184, 29603394379) (Tr.node (17179869184, 29449830145) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256857) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29853738425) (Tr.node (17179869184, 29470325489) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532832558) .nil .nil) .nil))) tailBranch111038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111040 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111039 tailBranch107199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111041 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109120 tailBranch111040

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 61356199286)`. -/
def tailBranch111042 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 61356199286) tailBranch110081 tailBranch111041

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111042 tailBranch110562

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 73946059550)`. -/
def tailBranch111044 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 73946059550) tailBranch110803 tailBranch111043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 110572313052)`. -/
def tailBranch111045 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 110572313052) tailBranch111044 tailBranch110924

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111053 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585577477) (Tr.node (17179869184, 29669442212) (Tr.node
    (17179869184, 29453274499) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520469358) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033823950) (Tr.node
    (17179869184, 29491126049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555263202) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430774127) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129834759)`. -/
def tailBranch111054 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129834759) (Tr.node (17179869184, 31095359607) (Tr.node (17179869184,
    30146140183) (Tr.node (17179869184, 29603325529) (Tr.node (17179869184, 29449826342) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256482) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29852814591) (Tr.node (17179869184, 29470282957) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532642526) .nil .nil) .nil))) tailBranch111053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111055 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111054 tailBranch107214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111056 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109135 tailBranch111055

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60840684598)`. -/
def tailBranch111057 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60840684598) tailBranch110096 tailBranch111056

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 67016459577)`. -/
def tailBranch111058 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 67016459577) tailBranch111057 tailBranch110577

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111058 tailBranch110818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111060 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110939 tailBranch111059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111068 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585567465) (Tr.node (17179869184, 29669181704) (Tr.node
    (17179869184, 29453206456) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520439181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033814328) (Tr.node
    (17179869184, 29491096800) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555223743) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430686825) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34129771302)`. -/
def tailBranch111069 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34129771302) (Tr.node (17179869184, 31094501092) (Tr.node (17179869184,
    30146137671) (Tr.node (17179869184, 29603256697) (Tr.node (17179869184, 29449822539) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256107) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29851891078) (Tr.node (17179869184, 29470240431) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532452533) .nil .nil) .nil))) tailBranch111068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111070 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111069 tailBranch107229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111071 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109150 tailBranch111070

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 60335799840)`. -/
def tailBranch111072 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 60335799840) tailBranch110111 tailBranch111071

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60507100976)`. -/
def tailBranch111073 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60507100976) tailBranch111072 tailBranch110592

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111073 tailBranch110833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110954 tailBranch111074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111076 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111015 tailBranch111075

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111083 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585501177) (Tr.node (17179869184, 29668880084) (Tr.node
    (17179869184, 29453144443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520409009) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033813352) (Tr.node
    (17179869184, 29491062300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555184292) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430593683) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34128379716)`. -/
def tailBranch111084 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34128379716) (Tr.node (17179869184, 31092932085) (Tr.node (17179869184,
    30146116158) (Tr.node (17179869184, 29603170390) (Tr.node (17179869184, 29449819942) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503256099) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29850869817) (Tr.node (17179869184, 29470192322) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532262578) .nil .nil) .nil))) tailBranch111083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111085 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111084 tailBranch107244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111086 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109165 tailBranch111085

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59841115476)`. -/
def tailBranch111087 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59841115476) tailBranch110126 tailBranch111086

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60500995781)`. -/
def tailBranch111088 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60500995781) tailBranch111087 tailBranch110607

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111088 tailBranch110848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110969 tailBranch111089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(274877906944, 444918075802)`. -/
def tailBranch111091 : Tr (ℕ × ℕ) :=
  Tr.node (274877906944, 444918075802) tailBranch111030 tailBranch111090

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111098 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585329257) (Tr.node (17179869184, 29668619718) (Tr.node
    (17179869184, 29453088179) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520371848) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033803744) (Tr.node
    (17179869184, 29491027806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555133793) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430506400) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126992671)`. -/
def tailBranch111099 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126992671) (Tr.node (17179869184, 31090442499) (Tr.node (17179869184,
    30146113644) (Tr.node (17179869184, 29603064643) (Tr.node (17179869184, 29449817344) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255904) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29849946916) (Tr.node (17179869184, 29470144219) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29532072662) .nil .nil) .nil))) tailBranch111098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111100 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111099 tailBranch107259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111101 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109180 tailBranch111100

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59356227488)`. -/
def tailBranch111102 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59356227488) tailBranch110141 tailBranch111101

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 60495220763)`. -/
def tailBranch111103 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 60495220763) tailBranch111102 tailBranch110622

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111103 tailBranch110863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch110984 tailBranch111104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(137438953472, 152299416690)`. -/
def tailBranch111106 : Tr (ℕ × ℕ) :=
  Tr.node (137438953472, 152299416690) tailBranch111045 tailBranch111105

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(549755813888, 1483286220167)`. -/
def tailBranch111107 : Tr (ℕ × ℕ) :=
  Tr.node (549755813888, 1483286220167) tailBranch111106 tailBranch111076

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111113 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30585157466) (Tr.node (17179869184, 29668318290) (Tr.node
    (17179869184, 29453031923) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520334694) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033776601) (Tr.node
    (17179869184, 29490987631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555070889) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430413281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126934406)`. -/
def tailBranch111114 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126934406) (Tr.node (17179869184, 31087955951) (Tr.node (17179869184,
    30146092170) (Tr.node (17179869184, 29602978375) (Tr.node (17179869184, 29449814747) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255897) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29849117331) (Tr.node (17179869184, 29470090191) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531862999) .nil .nil) .nil))) tailBranch111113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111115 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111114 tailBranch107274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111116 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch109195 tailBranch111115

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 59355307223)`. -/
def tailBranch111117 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 59355307223) tailBranch110156 tailBranch111116

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(34359738368, 56655513447)`. -/
def tailBranch111118 : Tr (ℕ × ℕ) :=
  Tr.node (34359738368, 56655513447) tailBranch111117 tailBranch110637

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111118 tailBranch110878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(68719476736, 188312024189)`. -/
def tailBranch111120 : Tr (ℕ × ℕ) :=
  Tr.node (68719476736, 188312024189) tailBranch110999 tailBranch111119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111121 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111120 tailBranch111060

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111122 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111091 tailBranch111121

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch111107 tailBranch111122

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111128 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584985804) (Tr.node (17179869184, 29668016951) (Tr.node
    (17179869184, 29452975675) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520297546) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033749470) (Tr.node
    (17179869184, 29490947462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29555008000) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430320172) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34126876329)`. -/
def tailBranch111129 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34126876329) (Tr.node (17179869184, 31085472433) (Tr.node (17179869184,
    30146070707) (Tr.node (17179869184, 29602892130) (Tr.node (17179869184, 29449812150) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255890) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29848288036) (Tr.node (17179869184, 29470036171) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531653379) .nil .nil) .nil))) tailBranch111128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111143 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584659877) (Tr.node (17179869184, 29667715701) (Tr.node
    (17179869184, 29452924891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520252691) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033695949) (Tr.node
    (17179869184, 29490907300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554957530) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430232920) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125524077)`. -/
def tailBranch111144 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125524077) (Tr.node (17179869184, 31083908093) (Tr.node (17179869184,
    30146049256) (Tr.node (17179869184, 29602823365) (Tr.node (17179869184, 29449810528) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503255694) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29847546965) (Tr.node (17179869184, 29469975886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531463570) .nil .nil) .nil))) tailBranch111143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111158 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584488376) (Tr.node (17179869184, 29667455607) (Tr.node
    (17179869184, 29452868659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520199405) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033642450) (Tr.node
    (17179869184, 29490861030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554918110) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430139833) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34125468526)`. -/
def tailBranch111159 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34125468526) (Tr.node (17179869184, 31083049979) (Tr.node (17179869184,
    30146046732) (Tr.node (17179869184, 29602770095) (Tr.node (17179869184, 29449809653) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254757) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29846889101) (Tr.node (17179869184, 29469915610) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531254039) .nil .nil) .nil))) tailBranch111158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111173 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584422023) (Tr.node (17179869184, 29667154548) (Tr.node
    (17179869184, 29452812433) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520154565) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033615334) (Tr.node
    (17179869184, 29490820879) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554867666) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29430040727) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34122827026)`. -/
def tailBranch111174 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34122827026) (Tr.node (17179869184, 31082686683) (Tr.node (17179869184,
    30146044628) (Tr.node (17179869184, 29602701370) (Tr.node (17179869184, 29449809295) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254561) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29846231466) (Tr.node (17179869184, 29469848729) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29531064305) .nil .nil) .nil))) tailBranch111173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111188 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584355719) (Tr.node (17179869184, 29666853578) (Tr.node
    (17179869184, 29452756216) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520109733) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033588230) (Tr.node
    (17179869184, 29490780734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554817233) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429941632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34120193979)`. -/
def tailBranch111189 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34120193979) (Tr.node (17179869184, 31082323828) (Tr.node (17179869184,
    30146042525) (Tr.node (17179869184, 29602632662) (Tr.node (17179869184, 29449808938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254366) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29845574060) (Tr.node (17179869184, 29469781858) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530874608) .nil .nil) .nil))) tailBranch111188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111203 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584184795) (Tr.node (17179869184, 29666508699) (Tr.node
    (17179869184, 29452705457) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29520056479) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033578606) (Tr.node
    (17179869184, 29490746271) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554754429) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429842548) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34111213540)`. -/
def tailBranch111204 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34111213540) (Tr.node (17179869184, 31081961413) (Tr.node (17179869184,
    30146040423) (Tr.node (17179869184, 29602563972) (Tr.node (17179869184, 29449808063) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503254359) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29844916883) (Tr.node (17179869184, 29469708042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530703711) .nil .nil) .nil))) tailBranch111203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111218 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30584118531) (Tr.node (17179869184, 29666116954) (Tr.node
    (17179869184, 29452649255) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519994084) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033577606) (Tr.node
    (17179869184, 29490717055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554691640) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429737260) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34108583058)`. -/
def tailBranch111219 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34108583058) (Tr.node (17179869184, 31081882810) (Tr.node (17179869184,
    30146038322) (Tr.node (17179869184, 29602510746) (Tr.node (17179869184, 29449806443) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253986) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29844177219) (Tr.node (17179869184, 29469641189) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530550625) .nil .nil) .nil))) tailBranch111218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111233 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583947958) (Tr.node (17179869184, 29665675386) (Tr.node
    (17179869184, 29452587334) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519921826) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033576396) (Tr.node
    (17179869184, 29490692651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554641236) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429625579) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34105960913)`. -/
def tailBranch111234 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34105960913) (Tr.node (17179869184, 31081881169) (Tr.node (17179869184,
    30146035825) (Tr.node (17179869184, 29602471009) (Tr.node (17179869184, 29449805568) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253979) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29843437813) (Tr.node (17179869184, 29469567396) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530397570) .nil .nil) .nil))) tailBranch111233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111248 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583777513) (Tr.node (17179869184, 29665233949) (Tr.node
    (17179869184, 29452525421) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519849581) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033575186) (Tr.node
    (17179869184, 29490668251) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554590843) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429513912) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34103347053)`. -/
def tailBranch111249 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34103347053) (Tr.node (17179869184, 31081879530) (Tr.node (17179869184,
    30146033330) (Tr.node (17179869184, 29602431282) (Tr.node (17179869184, 29449804694) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253972) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29842698664) (Tr.node (17179869184, 29469493613) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530244545) .nil .nil) .nil))) tailBranch111248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111263 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583607195) (Tr.node (17179869184, 29664842522) (Tr.node
    (17179869184, 29452469241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519787217) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033574190) (Tr.node
    (17179869184, 29490639050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554551467) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429395668) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34094556443)`. -/
def tailBranch111264 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34094556443) (Tr.node (17179869184, 31081749929) (Tr.node (17179869184,
    30146012138) (Tr.node (17179869184, 29602403065) (Tr.node (17179869184, 29449804336) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253965) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29841872338) (Tr.node (17179869184, 29469426787) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29530091552) .nil .nil) .nil))) tailBranch111263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111278 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583540949) (Tr.node (17179869184, 29664401360) (Tr.node
    (17179869184, 29452418512) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519715001) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033573195) (Tr.node
    (17179869184, 29490609853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554521746) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429270660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34076027069)`. -/
def tailBranch111279 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34076027069) (Tr.node (17179869184, 31081289229) (Tr.node (17179869184,
    30145990957) (Tr.node (17179869184, 29602384389) (Tr.node (17179869184, 29449804268) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253957) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29841133673) (Tr.node (17179869184, 29469353026) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529955364) .nil .nil) .nil))) tailBranch111278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111293 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583370980) (Tr.node (17179869184, 29664010149) (Tr.node
    (17179869184, 29452372956) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519642798) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033572201) (Tr.node
    (17179869184, 29490585463) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554500322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429138702) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34067266596)`. -/
def tailBranch111294 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34067266596) (Tr.node (17179869184, 31081159664) (Tr.node (17179869184,
    30145988455) (Tr.node (17179869184, 29602373289) (Tr.node (17179869184, 29449804262) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253763) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29840307953) (Tr.node (17179869184, 29469279276) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529802437) .nil .nil) .nil))) tailBranch111293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111308 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30583201137) (Tr.node (17179869184, 29663619053) (Tr.node
    (17179869184, 29452327405) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519570608) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033571207) (Tr.node
    (17179869184, 29490561076) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554478902) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29429006760) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34058533458)`. -/
def tailBranch111309 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34058533458) (Tr.node (17179869184, 31081030254) (Tr.node (17179869184,
    30145985955) (Tr.node (17179869184, 29602362192) (Tr.node (17179869184, 29449804256) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253569) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29839482519) (Tr.node (17179869184, 29469205537) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529649540) .nil .nil) .nil))) tailBranch111308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111323 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30582880091) (Tr.node (17179869184, 29663228073) (Tr.node
    (17179869184, 29452286747) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519508284) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033570007) (Tr.node
    (17179869184, 29490531895) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554464418) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428881795) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34055892693)`. -/
def tailBranch111324 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34055892693) (Tr.node (17179869184, 31080901000) (Tr.node (17179869184,
    30145964838) (Tr.node (17179869184, 29602343535) (Tr.node (17179869184, 29449804251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253562) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29838744564) (Tr.node (17179869184, 29469124527) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529513428) .nil .nil) .nil))) tailBranch111323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111338 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30582360442) (Tr.node (17179869184, 29662787477) (Tr.node
    (17179869184, 29452241210) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519455098) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033559857) (Tr.node
    (17179869184, 29490497490) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554449937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428756844) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34047237914)`. -/
def tailBranch111339 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34047237914) (Tr.node (17179869184, 31080444055) (Tr.node (17179869184,
    30145906985) (Tr.node (17179869184, 29602324883) (Tr.node (17179869184, 29449804079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503253190) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29837919735) (Tr.node (17179869184, 29469035908) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529360597) .nil .nil) .nil))) tailBranch111338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111353 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30581594997) (Tr.node (17179869184, 29662396712) (Tr.node
    (17179869184, 29452200562) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519410323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033558656) (Tr.node
    (17179869184, 29490468316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554435459) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428638677) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34044600244)`. -/
def tailBranch111354 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34044600244) (Tr.node (17179869184, 31080314837) (Tr.node (17179869184,
    30145849164) (Tr.node (17179869184, 29602296728) (Tr.node (17179869184, 29449803516) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503251903) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29837095191) (Tr.node (17179869184, 29468954921) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529224537) .nil .nil) .nil))) tailBranch111353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111368 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30580830120) (Tr.node (17179869184, 29662006063) (Tr.node
    (17179869184, 29452159919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519365555) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033557456) (Tr.node
    (17179869184, 29490439148) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554420985) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428520525) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34041970703)`. -/
def tailBranch111369 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34041970703) (Tr.node (17179869184, 31080185775) (Tr.node (17179869184,
    30145791373) (Tr.node (17179869184, 29602268580) (Tr.node (17179869184, 29449802952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503250616) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29836270933) (Tr.node (17179869184, 29468873946) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29529088504) .nil .nil) .nil))) tailBranch111368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111383 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30579772920) (Tr.node (17179869184, 29661565886) (Tr.node
    (17179869184, 29452114402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519320796) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033556473) (Tr.node
    (17179869184, 29490404760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554399596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428408964) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039349240)`. -/
def tailBranch111384 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039349240) (Tr.node (17179869184, 31080056866) (Tr.node (17179869184,
    30145770257) (Tr.node (17179869184, 29602249937) (Tr.node (17179869184, 29449801770) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503247864) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29835533913) (Tr.node (17179869184, 29468785367) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528968255) .nil .nil) .nil))) tailBranch111383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111398 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30578716502) (Tr.node (17179869184, 29661073257) (Tr.node
    (17179869184, 29452073769) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519283717) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033555276) (Tr.node
    (17179869184, 29490364727) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554385127) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428290840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34039245923)`. -/
def tailBranch111399 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34039245923) (Tr.node (17179869184, 31080054893) (Tr.node (17179869184,
    30145749153) (Tr.node (17179869184, 29602238846) (Tr.node (17179869184, 29449799742) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503245112) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29834879197) (Tr.node (17179869184, 29468704413) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528832280) .nil .nil) .nil))) tailBranch111398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111413 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30577321613) (Tr.node (17179869184, 29660633323) (Tr.node
    (17179869184, 29452028264) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519238976) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033554079) (Tr.node
    (17179869184, 29490324700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554363749) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428165967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34038308297)`. -/
def tailBranch111414 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34038308297) (Tr.node (17179869184, 31079926560) (Tr.node (17179869184,
    30145728059) (Tr.node (17179869184, 29602220215) (Tr.node (17179869184, 29449798559) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503243825) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29834142717) (Tr.node (17179869184, 29468615861) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528679622) .nil .nil) .nil))) tailBranch111413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111428 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30575927756) (Tr.node (17179869184, 29660193519) (Tr.node
    (17179869184, 29451982766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519194243) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033552883) (Tr.node
    (17179869184, 29490284679) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554342377) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29428041108) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34037373526)`. -/
def tailBranch111429 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34037373526) (Tr.node (17179869184, 31079798379) (Tr.node (17179869184,
    30145706977) (Tr.node (17179869184, 29602201589) (Tr.node (17179869184, 29449797377) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503242539) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29833406491) (Tr.node (17179869184, 29468527322) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528526994) .nil .nil) .nil))) tailBranch111428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111443 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30574873213) (Tr.node (17179869184, 29659701356) (Tr.node
    (17179869184, 29451937273) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519157181) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033551907) (Tr.node
    (17179869184, 29490238589) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554321009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427923024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34032342995)`. -/
def tailBranch111444 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34032342995) (Tr.node (17179869184, 31079670351) (Tr.node (17179869184,
    30145649439) (Tr.node (17179869184, 29602173490) (Tr.node (17179869184, 29449796814) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503242167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29832670521) (Tr.node (17179869184, 29468430848) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528391096) .nil .nil) .nil))) tailBranch111443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111458 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30573481681) (Tr.node (17179869184, 29659209338) (Tr.node
    (17179869184, 29451896660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519120125) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033542493) (Tr.node
    (17179869184, 29490198579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554306549) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427798196) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34020014428)`. -/
def tailBranch111459 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34020014428) (Tr.node (17179869184, 31079668288) (Tr.node (17179869184,
    30145628365) (Tr.node (17179869184, 29602133985) (Tr.node (17179869184, 29449796251) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240881) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29831934805) (Tr.node (17179869184, 29468326101) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528270950) .nil .nil) .nil))) tailBranch111458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111473 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30571707111) (Tr.node (17179869184, 29658662083) (Tr.node
    (17179869184, 29451860650) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519090015) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033516005) (Tr.node
    (17179869184, 29490158576) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554297649) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427673382) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34014997076)`. -/
def tailBranch111474 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34014997076) (Tr.node (17179869184, 31079597417) (Tr.node (17179869184,
    30145625808) (Tr.node (17179869184, 29602094489) (Tr.node (17179869184, 29449796079) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240509) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29831199343) (Tr.node (17179869184, 29468212743) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29528135110) .nil .nil) .nil))) tailBranch111473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111488 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30569933848) (Tr.node (17179869184, 29658114989) (Tr.node
    (17179869184, 29451824644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519059910) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033489529) (Tr.node
    (17179869184, 29490118579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554288752) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427548582) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34009994814)`. -/
def tailBranch111489 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34009994814) (Tr.node (17179869184, 31079526630) (Tr.node (17179869184,
    30145623252) (Tr.node (17179869184, 29602055004) (Tr.node (17179869184, 29449795908) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240137) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29830464136) (Tr.node (17179869184, 29468099402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527999297) .nil .nil) .nil))) tailBranch111488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111503 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30567732354) (Tr.node (17179869184, 29657623373) (Tr.node
    (17179869184, 29451784049) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519036026) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033437389) (Tr.node
    (17179869184, 29490072520) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554284068) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427423798) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 34005007551)`. -/
def tailBranch111504 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 34005007551) (Tr.node (17179869184, 31079455926) (Tr.node (17179869184,
    30145621328) (Tr.node (17179869184, 29602002194) (Tr.node (17179869184, 29449795345) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503240129) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29829810840) (Tr.node (17179869184, 29467994698) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527863512) .nil .nil) .nil))) tailBranch111503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111518 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30565961404) (Tr.node (17179869184, 29657184238) (Tr.node
    (17179869184, 29451743460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29519012146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033351004) (Tr.node
    (17179869184, 29490019974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554275176) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427299028) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33992905298)`. -/
def tailBranch111519 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33992905298) (Tr.node (17179869184, 31079385306) (Tr.node (17179869184,
    30145618780) (Tr.node (17179869184, 29601934134) (Tr.node (17179869184, 29449794164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239758) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29829234566) (Tr.node (17179869184, 29467898286) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527743454) .nil .nil) .nil))) tailBranch111518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111533 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30564191756) (Tr.node (17179869184, 29656794597) (Tr.node
    (17179869184, 29451707467) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518982060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033221815) (Tr.node
    (17179869184, 29489960516) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554260739) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427181023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33970655140)`. -/
def tailBranch111534 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33970655140) (Tr.node (17179869184, 31079314770) (Tr.node (17179869184,
    30145616862) (Tr.node (17179869184, 29601848903) (Tr.node (17179869184, 29449793601) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239386) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29828581748) (Tr.node (17179869184, 29467793612) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527638150) .nil .nil) .nil))) tailBranch111533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111548 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30562423409) (Tr.node (17179869184, 29656405069) (Tr.node
    (17179869184, 29451671480) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518951979) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30033092679) (Tr.node
    (17179869184, 29489901067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554246305) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29427063032) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33948471104)`. -/
def tailBranch111549 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33948471104) (Tr.node (17179869184, 31079244316) (Tr.node (17179869184,
    30145614945) (Tr.node (17179869184, 29601763693) (Tr.node (17179869184, 29449793038) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239015) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29827929155) (Tr.node (17179869184, 29467688954) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527532867) .nil .nil) .nil))) tailBranch111548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111563 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30561037183) (Tr.node (17179869184, 29655966351) (Tr.node
    (17179869184, 29451639811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518928110) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032963598) (Tr.node
    (17179869184, 29489834284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554224996) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426938307) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33936425413)`. -/
def tailBranch111564 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33936425413) (Tr.node (17179869184, 31078915306) (Tr.node (17179869184,
    30145595935) (Tr.node (17179869184, 29601695678) (Tr.node (17179869184, 29449792867) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503239007) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29827195361) (Tr.node (17179869184, 29467584311) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527441360) .nil .nil) .nil))) tailBranch111563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111578 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30559986162) (Tr.node (17179869184, 29655475550) (Tr.node
    (17179869184, 29451608146) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518898042) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032877310) (Tr.node
    (17179869184, 29489759742) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554195482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426820343) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33924415307)`. -/
def tailBranch111579 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33924415307) (Tr.node (17179869184, 31078586684) (Tr.node (17179869184,
    30145594015) (Tr.node (17179869184, 29601610516) (Tr.node (17179869184, 29449792861) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503238816) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29826461821) (Tr.node (17179869184, 29467471074) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527336122) .nil .nil) .nil))) tailBranch111578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111593 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30558602232) (Tr.node (17179869184, 29654984893) (Tr.node
    (17179869184, 29451580523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518861063) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032748356) (Tr.node
    (17179869184, 29489692978) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554174181) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426695649) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33902495230)`. -/
def tailBranch111594 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33902495230) (Tr.node (17179869184, 31077812014) (Tr.node (17179869184,
    30145592097) (Tr.node (17179869184, 29601506293) (Tr.node (17179869184, 29449792855) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503237896) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29825809849) (Tr.node (17179869184, 29467366460) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527244649) .nil .nil) .nil))) tailBranch111593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111608 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30557219315) (Tr.node (17179869184, 29654494379) (Tr.node
    (17179869184, 29451552903) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518824090) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032619457) (Tr.node
    (17179869184, 29489626225) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554152885) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426570969) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33880639530)`. -/
def tailBranch111609 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33880639530) (Tr.node (17179869184, 31077038254) (Tr.node (17179869184,
    30145590180) (Tr.node (17179869184, 29601402097) (Tr.node (17179869184, 29449792849) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236976) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29825158102) (Tr.node (17179869184, 29467261860) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527153195) .nil .nil) .nil))) tailBranch111608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111623 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30555458918) (Tr.node (17179869184, 29654056131) (Tr.node
    (17179869184, 29451521252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518779497) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032439442) (Tr.node
    (17179869184, 29489566817) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554131594) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426453045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33846078427)`. -/
def tailBranch111624 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33846078427) (Tr.node (17179869184, 31076709962) (Tr.node (17179869184,
    30145571251) (Tr.node (17179869184, 29601297927) (Tr.node (17179869184, 29449792677) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236785) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29824583013) (Tr.node (17179869184, 29467148674) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29527061759) .nil .nil) .nil))) tailBranch111623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111638 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30553276197) (Tr.node (17179869184, 29653667176) (Tr.node
    (17179869184, 29451493639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518726575) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032199848) (Tr.node
    (17179869184, 29489514323) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554102113) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426341687) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33811618233)`. -/
def tailBranch111639 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33811618233) (Tr.node (17179869184, 31076638665) (Tr.node (17179869184,
    30145517762) (Tr.node (17179869184, 29601172806) (Tr.node (17179869184, 29449792115) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236777) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29824079742) (Tr.node (17179869184, 29467044103) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526970341) .nil .nil) .nil))) tailBranch111638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111653 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30551518082) (Tr.node (17179869184, 29653229199) (Tr.node
    (17179869184, 29451469786) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518673661) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30032019961) (Tr.node
    (17179869184, 29489468315) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554080829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426236705) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33777258359)`. -/
def tailBranch111654 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33777258359) (Tr.node (17179869184, 31076567450) (Tr.node (17179869184,
    30145412220) (Tr.node (17179869184, 29601068684) (Tr.node (17179869184, 29449790938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236770) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29823505075) (Tr.node (17179869184, 29466947804) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526891704) .nil .nil) .nil))) tailBranch111653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111668 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30549761251) (Tr.node (17179869184, 29652791350) (Tr.node
    (17179869184, 29451445937) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518620758) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031840148) (Tr.node
    (17179869184, 29489422314) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554059551) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426131736) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33742998224)`. -/
def tailBranch111669 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33742998224) (Tr.node (17179869184, 31076496319) (Tr.node (17179869184,
    30145306734) (Tr.node (17179869184, 29600964589) (Tr.node (17179869184, 29449789760) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236763) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29822930606) (Tr.node (17179869184, 29466851518) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526813082) .nil .nil) .nil))) tailBranch111668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111683 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30548005703) (Tr.node (17179869184, 29652402709) (Tr.node
    (17179869184, 29451418336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518558822) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031600908) (Tr.node
    (17179869184, 29489376320) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554030093) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29426032952) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33721329082)`. -/
def tailBranch111684 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33721329082) (Tr.node (17179869184, 31076494916) (Tr.node (17179869184,
    30145201303) (Tr.node (17179869184, 29600839575) (Tr.node (17179869184, 29449788582) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236572) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29822280116) (Tr.node (17179869184, 29466746994) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526746270) .nil .nil) .nil))) tailBranch111683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111698 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30546627289) (Tr.node (17179869184, 29651965131) (Tr.node
    (17179869184, 29451390739) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518505936) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031361768) (Tr.node
    (17179869184, 29489336379) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29554008823) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425940165) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33687306763)`. -/
def tailBranch111699 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33687306763) (Tr.node (17179869184, 31076424139) (Tr.node (17179869184,
    30145147859) (Tr.node (17179869184, 29600735527) (Tr.node (17179869184, 29449786564) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503236382) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29821706017) (Tr.node (17179869184, 29466642485) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526667683) .nil .nil) .nil))) tailBranch111698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111713 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30544874592) (Tr.node (17179869184, 29651475747) (Tr.node
    (17179869184, 29451363145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518461383) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031182135) (Tr.node
    (17179869184, 29489290400) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553994406) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425853186) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33665730679)`. -/
def tailBranch111714 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33665730679) (Tr.node (17179869184, 31076422765) (Tr.node (17179869184,
    30145128881) (Tr.node (17179869184, 29600610582) (Tr.node (17179869184, 29449783481) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503235464) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29821132116) (Tr.node (17179869184, 29466546238) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526576371) .nil .nil) .nil))) tailBranch111713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111728 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30543123171) (Tr.node (17179869184, 29650986506) (Tr.node
    (17179869184, 29451335555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518416839) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30031002576) (Tr.node
    (17179869184, 29489244428) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553979993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425766216) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33644216506)`. -/
def tailBranch111729 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33644216506) (Tr.node (17179869184, 31076421392) (Tr.node (17179869184,
    30145109913) (Tr.node (17179869184, 29600485668) (Tr.node (17179869184, 29449780398) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234547) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29820558412) (Tr.node (17179869184, 29466450005) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526485077) .nil .nil) .nil))) tailBranch111728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111743 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30541747255) (Tr.node (17179869184, 29650442626) (Tr.node
    (17179869184, 29451311720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518363986) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030763788) (Tr.node
    (17179869184, 29489204503) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553958741) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425679257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33632228599)`. -/
def tailBranch111744 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33632228599) (Tr.node (17179869184, 31076306525) (Tr.node (17179869184,
    30145056600) (Tr.node (17179869184, 29600360786) (Tr.node (17179869184, 29449778380) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234356) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29819908897) (Tr.node (17179869184, 29466345543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526406532) .nil .nil) .nil))) tailBranch111743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111758 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30540701143) (Tr.node (17179869184, 29649953655) (Tr.node
    (17179869184, 29451284137) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518319456) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030457403) (Tr.node
    (17179869184, 29489158547) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553937492) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425586515) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33620274894)`. -/
def tailBranch111759 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33620274894) (Tr.node (17179869184, 31076305129) (Tr.node (17179869184,
    30144951642) (Tr.node (17179869184, 29600213131) (Tr.node (17179869184, 29449775298) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234349) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29819335562) (Tr.node (17179869184, 29466232518) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526339774) .nil .nil) .nil))) tailBranch111758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111773 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30539655792) (Tr.node (17179869184, 29649516642) (Tr.node
    (17179869184, 29451252535) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518282535) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30030075072) (Tr.node
    (17179869184, 29489106136) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553908088) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425499576) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33608355197)`. -/
def tailBranch111774 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33608355197) (Tr.node (17179869184, 31076190764) (Tr.node (17179869184,
    30144777795) (Tr.node (17179869184, 29600088307) (Tr.node (17179869184, 29449770927) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503234159) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29818833608) (Tr.node (17179869184, 29466119509) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526273029) .nil .nil) .nil))) tailBranch111773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111788 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30538611201) (Tr.node (17179869184, 29649079758) (Tr.node
    (17179869184, 29451220938) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518245621) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029692901) (Tr.node
    (17179869184, 29489053734) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553878691) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425412646) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33596469314)`. -/
def tailBranch111789 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33596469314) (Tr.node (17179869184, 31076076530) (Tr.node (17179869184,
    30144604040) (Tr.node (17179869184, 29599963515) (Tr.node (17179869184, 29449766556) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233969) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29818331828) (Tr.node (17179869184, 29466006516) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526206297) .nil .nil) .nil))) tailBranch111788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111803 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30537567368) (Tr.node (17179869184, 29648643000) (Tr.node
    (17179869184, 29451193365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518201119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029310889) (Tr.node
    (17179869184, 29489007796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553857454) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425319938) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33591210641)`. -/
def tailBranch111804 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33591210641) (Tr.node (17179869184, 31076075088) (Tr.node (17179869184,
    30144344304) (Tr.node (17179869184, 29599859617) (Tr.node (17179869184, 29449760673) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233779) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29817896596) (Tr.node (17179869184, 29465902111) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526139578) .nil .nil) .nil))) tailBranch111803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111818 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30536806652) (Tr.node (17179869184, 29648255200) (Tr.node
    (17179869184, 29451161776) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518148323) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30029004924) (Tr.node
    (17179869184, 29488961866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553836221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425221268) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33589898982)`. -/
def tailBranch111819 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33589898982) (Tr.node (17179869184, 31076006797) (Tr.node (17179869184,
    30144084705) (Tr.node (17179869184, 29599734894) (Tr.node (17179869184, 29449753053) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233771) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29817395183) (Tr.node (17179869184, 29465789151) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526083671) .nil .nil) .nil))) tailBranch111818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111833 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30535764553) (Tr.node (17179869184, 29647818712) (Tr.node
    (17179869184, 29451134211) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518095537) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028699086) (Tr.node
    (17179869184, 29488921972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553806848) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425116451) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33584684609)`. -/
def tailBranch111834 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33584684609) (Tr.node (17179869184, 31075938584) (Tr.node (17179869184,
    30143911144) (Tr.node (17179869184, 29599587456) (Tr.node (17179869184, 29449743472) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233405) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29816822957) (Tr.node (17179869184, 29465676208) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29526016982) .nil .nil) .nil))) tailBranch111833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111848 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30534723209) (Tr.node (17179869184, 29647382351) (Tr.node
    (17179869184, 29451106649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29518042760) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028393375) (Tr.node
    (17179869184, 29488882084) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553777481) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29425011646) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33579484863)`. -/
def tailBranch111849 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33579484863) (Tr.node (17179869184, 31075870450) (Tr.node (17179869184,
    30143737674) (Tr.node (17179869184, 29599440056) (Tr.node (17179869184, 29449733893) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233038) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29816250927) (Tr.node (17179869184, 29465563281) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525950307) .nil .nil) .nil))) tailBranch111848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111863 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30533963769) (Tr.node (17179869184, 29646946118) (Tr.node
    (17179869184, 29451079091) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517998286) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30028012098) (Tr.node
    (17179869184, 29488836177) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553756259) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424900511) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33578169645)`. -/
def tailBranch111864 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33578169645) (Tr.node (17179869184, 31075558401) (Tr.node (17179869184,
    30143632850) (Tr.node (17179869184, 29599315417) (Tr.node (17179869184, 29449724315) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503233031) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29815603515) (Tr.node (17179869184, 29465441471) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525894429) .nil .nil) .nil))) tailBranch111863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111878 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30532924150) (Tr.node (17179869184, 29646510012) (Tr.node
    (17179869184, 29451055279) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517945531) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30027546990) (Tr.node
    (17179869184, 29488796300) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553726907) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424789389) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33573013236)`. -/
def tailBranch111879 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33573013236) (Tr.node (17179869184, 31074826490) (Tr.node (17179869184,
    30143579427) (Tr.node (17179869184, 29599190809) (Tr.node (17179869184, 29449712554) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232664) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29815031852) (Tr.node (17179869184, 29465328575) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525848393) .nil .nil) .nil))) tailBranch111878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111893 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30531560952) (Tr.node (17179869184, 29646022463) (Tr.node
    (17179869184, 29451034939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517901072) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30027165996) (Tr.node
    (17179869184, 29488762028) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553697562) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424671755) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33571698165)`. -/
def tailBranch111894 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33571698165) (Tr.node (17179869184, 31073499982) (Tr.node (17179869184,
    30143560218) (Tr.node (17179869184, 29599043533) (Tr.node (17179869184, 29449702978) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232657) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29814384910) (Tr.node (17179869184, 29465206801) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525811243) .nil .nil) .nil))) tailBranch111893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111908 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30530198738) (Tr.node (17179869184, 29645535056) (Tr.node
    (17179869184, 29451014602) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517856620) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30026785161) (Tr.node
    (17179869184, 29488727760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553668223) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424554135) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33570386742)`. -/
def tailBranch111909 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33570386742) (Tr.node (17179869184, 31072174994) (Tr.node (17179869184,
    30143541018) (Tr.node (17179869184, 29598896294) (Tr.node (17179869184, 29449693404) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232650) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29813738189) (Tr.node (17179869184, 29465085045) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525774100) .nil .nil) .nil))) tailBranch111908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111923 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30528470277) (Tr.node (17179869184, 29645099302) (Tr.node
    (17179869184, 29450997462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517812177) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30026320705) (Tr.node
    (17179869184, 29488698670) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553629451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424429820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33569078946)`. -/
def tailBranch111924 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33569078946) (Tr.node (17179869184, 31070851523) (Tr.node (17179869184,
    30143538884) (Tr.node (17179869184, 29598724519) (Tr.node (17179869184, 29449685789) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232460) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29813167063) (Tr.node (17179869184, 29464972194) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525744884) .nil .nil) .nil))) tailBranch111923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111938 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30526743062) (Tr.node (17179869184, 29644712281) (Tr.node
    (17179869184, 29450977130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517759465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30025764416) (Tr.node
    (17179869184, 29488674332) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553579939) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424298627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33564021128)`. -/
def tailBranch111939 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33564021128) (Tr.node (17179869184, 31070121223) (Tr.node (17179869184,
    30143519718) (Tr.node (17179869184, 29598577349) (Tr.node (17179869184, 29449676217) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232271) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29812520811) (Tr.node (17179869184, 29464859360) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525707758) .nil .nil) .nil))) tailBranch111938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111953 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30524607275) (Tr.node (17179869184, 29644371078) (Tr.node
    (17179869184, 29450953337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517715037) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30025108102) (Tr.node
    (17179869184, 29488649997) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553530437) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424174341) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33558977224)`. -/
def tailBranch111954 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33558977224) (Tr.node (17179869184, 31069391757) (Tr.node (17179869184,
    30143500563) (Tr.node (17179869184, 29598405668) (Tr.node (17179869184, 29449668604) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232264) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29811950051) (Tr.node (17179869184, 29464737658) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525661777) .nil .nil) .nil))) tailBranch111953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111968 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30522473026) (Tr.node (17179869184, 29644029974) (Tr.node
    (17179869184, 29450929546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517670617) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30024452060) (Tr.node
    (17179869184, 29488625666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553480947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29424050069) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33553947157)`. -/
def tailBranch111969 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33553947157) (Tr.node (17179869184, 31068663123) (Tr.node (17179869184,
    30143481417) (Tr.node (17179869184, 29598234030) (Tr.node (17179869184, 29449660991) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232257) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29811379486) (Tr.node (17179869184, 29464615974) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525615806) .nil .nil) .nil))) tailBranch111968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111983 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30519888217) (Tr.node (17179869184, 29643643318) (Tr.node
    (17179869184, 29450905759) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517617936) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30023896383) (Tr.node
    (17179869184, 29488605660) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553442203) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423918923) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33542837956)`. -/
def tailBranch111984 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33542837956) (Tr.node (17179869184, 31068350151) (Tr.node (17179869184,
    30143428348) (Tr.node (17179869184, 29598086960) (Tr.node (17179869184, 29449651423) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503232068) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29810809116) (Tr.node (17179869184, 29464485092) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525578699) .nil .nil) .nil))) tailBranch111983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch111998 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30517756728) (Tr.node (17179869184, 29643256774) (Tr.node
    (17179869184, 29450878241) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517573531) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30023240928) (Tr.node
    (17179869184, 29488581337) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553392738) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423794679) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33537821986)`. -/
def tailBranch111999 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33537821986) (Tr.node (17179869184, 31067623746) (Tr.node (17179869184,
    30143324489) (Tr.node (17179869184, 29597939926) (Tr.node (17179869184, 29449641856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503231158) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29810309409) (Tr.node (17179869184, 29464363441) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525549504) .nil .nil) .nil))) tailBranch111998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112013 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30515175975) (Tr.node (17179869184, 29642821882) (Tr.node
    (17179869184, 29450854459) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517536691) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30022685672) (Tr.node
    (17179869184, 29488561336) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553331248) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423670450) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33536494485)`. -/
def tailBranch112014 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33536494485) (Tr.node (17179869184, 31066313905) (Tr.node (17179869184,
    30143271454) (Tr.node (17179869184, 29597792931) (Tr.node (17179869184, 29449630112) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503228988) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29809739453) (Tr.node (17179869184, 29464250680) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525520314) .nil .nil) .nil))) tailBranch112013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112028 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30512597074) (Tr.node (17179869184, 29642387116) (Tr.node
    (17179869184, 29450830681) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517499858) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30022130645) (Tr.node
    (17179869184, 29488541339) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553269772) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423546236) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33535170587)`. -/
def tailBranch112029 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33535170587) (Tr.node (17179869184, 31065005551) (Tr.node (17179869184,
    30143218446) (Tr.node (17179869184, 29597645972) (Tr.node (17179869184, 29449618369) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503226819) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29809169693) (Tr.node (17179869184, 29464137936) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525491131) .nil .nil) .nil))) tailBranch112028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112043 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30509527437) (Tr.node (17179869184, 29642000882) (Tr.node
    (17179869184, 29450810365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517455480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30021476089) (Tr.node
    (17179869184, 29488517029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553194978) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423415154) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533850271)`. -/
def tailBranch112044 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533850271) (Tr.node (17179869184, 31064280489) (Tr.node (17179869184,
    30143114813) (Tr.node (17179869184, 29597521639) (Tr.node (17179869184, 29449604226) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503222852) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29808670450) (Tr.node (17179869184, 29464025208) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525461953) .nil .nil) .nil))) tailBranch112043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112058 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30506951898) (Tr.node (17179869184, 29641566383) (Tr.node
    (17179869184, 29450786594) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517411110) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30020921482) (Tr.node
    (17179869184, 29488497036) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553133527) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423290967) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33533844459)`. -/
def tailBranch112059 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33533844459) (Tr.node (17179869184, 31063556248) (Tr.node (17179869184,
    30143061838) (Tr.node (17179869184, 29597374761) (Tr.node (17179869184, 29449590085) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503216549) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29808101103) (Tr.node (17179869184, 29463903630) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525439729) .nil .nil) .nil))) tailBranch112058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112073 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30504378204) (Tr.node (17179869184, 29641080809) (Tr.node
    (17179869184, 29450766283) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517366748) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30020458475) (Tr.node
    (17179869184, 29488480939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553084104) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423173488) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33532537852)`. -/
def tailBranch112074 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33532537852) (Tr.node (17179869184, 31063242811) (Tr.node (17179869184,
    30142958345) (Tr.node (17179869184, 29597203472) (Tr.node (17179869184, 29449573322) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503210248) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29807602178) (Tr.node (17179869184, 29463772871) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525410565) .nil .nil) .nil))) tailBranch112073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112088 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30501806354) (Tr.node (17179869184, 29640595376) (Tr.node
    (17179869184, 29450745976) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517322394) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30019995659) (Tr.node
    (17179869184, 29488464844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29553034692) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29423056023) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531234753)`. -/
def tailBranch112089 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531234753) (Tr.node (17179869184, 31062929728) (Tr.node (17179869184,
    30142854906) (Tr.node (17179869184, 29597032226) (Tr.node (17179869184, 29449556562) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503203948) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29807103424) (Tr.node (17179869184, 29463642130) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525381407) .nil .nil) .nil))) tailBranch112088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112103 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30498746603) (Tr.node (17179869184, 29640161227) (Tr.node
    (17179869184, 29450728855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517269804) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30019533035) (Tr.node
    (17179869184, 29488448752) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552995991) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422945075) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33531228088)`. -/
def tailBranch112104 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33531228088) (Tr.node (17179869184, 31062857087) (Tr.node (17179869184,
    30142801971) (Tr.node (17179869184, 29596885447) (Tr.node (17179869184, 29449542425) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503194778) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29806670357) (Tr.node (17179869184, 29463511407) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525344372) .nil .nil) .nil))) tailBranch112103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112118 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30496178095) (Tr.node (17179869184, 29639676091) (Tr.node
    (17179869184, 29450711737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517225465) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30018979462) (Tr.node
    (17179869184, 29488436130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552966689) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422827638) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33530282143)`. -/
def tailBranch112119 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33530282143) (Tr.node (17179869184, 31062545076) (Tr.node (17179869184,
    30142698671) (Tr.node (17179869184, 29596761239) (Tr.node (17179869184, 29449525669) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503188479) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29806237437) (Tr.node (17179869184, 29463389894) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525315224) .nil .nil) .nil))) tailBranch112118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112133 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30494057263) (Tr.node (17179869184, 29639191095) (Tr.node
    (17179869184, 29450691438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517188669) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30018326868) (Tr.node
    (17179869184, 29488420043) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552945478) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422703528) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33529338717)`. -/
def tailBranch112134 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33529338717) (Tr.node (17179869184, 31062472424) (Tr.node (17179869184,
    30142595424) (Tr.node (17179869184, 29596657708) (Tr.node (17179869184, 29449508915) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503184514) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805865488) (Tr.node (17179869184, 29463277253) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525293016) .nil .nil) .nil))) tailBranch112133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112148 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30491937945) (Tr.node (17179869184, 29638706241) (Tr.node
    (17179869184, 29450671141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517151881) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30017674544) (Tr.node
    (17179869184, 29488403958) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552924272) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422579432) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528397797)`. -/
def tailBranch112149 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528397797) (Tr.node (17179869184, 31062399853) (Tr.node (17179869184,
    30142492232) (Tr.node (17179869184, 29596554204) (Tr.node (17179869184, 29449492164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503180550) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805493666) (Tr.node (17179869184, 29463164627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525270813) .nil .nil) .nil))) tailBranch112148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112163 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30489375601) (Tr.node (17179869184, 29638272552) (Tr.node
    (17179869184, 29450654029) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517107569) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30017022489) (Tr.node
    (17179869184, 29488383992) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552903070) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422462034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528392490)`. -/
def tailBranch112164 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528392490) (Tr.node (17179869184, 31062089617) (Tr.node (17179869184,
    30142322222) (Tr.node (17179869184, 29596469478) (Tr.node (17179869184, 29449472572) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503174255) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29805061231) (Tr.node (17179869184, 29463060531) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525241685) .nil .nil) .nil))) tailBranch112163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112178 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30486328936) (Tr.node (17179869184, 29637838988) (Tr.node
    (17179869184, 29450636919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517055036) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30016469710) (Tr.node
    (17179869184, 29488359726) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552888647) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422351147) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33528387197)`. -/
def tailBranch112179 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33528387197) (Tr.node (17179869184, 31062017036) (Tr.node (17179869184,
    30142219107) (Tr.node (17179869184, 29596366030) (Tr.node (17179869184, 29449449919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503170292) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29804563656) (Tr.node (17179869184, 29462964627) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525212563) .nil .nil) .nil))) tailBranch112178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112193 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30482756833) (Tr.node (17179869184, 29637453683) (Tr.node
    (17179869184, 29450622720) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29517002513) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30016007943) (Tr.node
    (17179869184, 29488339765) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552874227) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422233778) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33527464277)`. -/
def tailBranch112194 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33527464277) (Tr.node (17179869184, 31061944535) (Tr.node (17179869184,
    30142166206) (Tr.node (17179869184, 29596281342) (Tr.node (17179869184, 29449430332) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503168122) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29803996421) (Tr.node (17179869184, 29462876577) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525190370) .nil .nil) .nil))) tailBranch112193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112208 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30479187272) (Tr.node (17179869184, 29637068490) (Tr.node
    (17179869184, 29450608522) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516950000) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30015546366) (Tr.node
    (17179869184, 29488319807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552859810) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422116422) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526543783)`. -/
def tailBranch112209 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526543783) (Tr.node (17179869184, 31061872116) (Tr.node (17179869184,
    30142113333) (Tr.node (17179869184, 29596196675) (Tr.node (17179869184, 29449410748) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503165952) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29803429379) (Tr.node (17179869184, 29462788539) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525168182) .nil .nil) .nil))) tailBranch112208

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112223 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30475052154) (Tr.node (17179869184, 29636635332) (Tr.node
    (17179869184, 29450596963) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516905716) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30015167488) (Tr.node
    (17179869184, 29488299852) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552845396) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29422005572) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33526539287)`. -/
def tailBranch112224 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33526539287) (Tr.node (17179869184, 31061564339) (Tr.node (17179869184,
    30142060487) (Tr.node (17179869184, 29596093316) (Tr.node (17179869184, 29449388104) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503161991) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802932266) (Tr.node (17179869184, 29462708016) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525139080) .nil .nil) .nil))) tailBranch112223

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112238 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30471487280) (Tr.node (17179869184, 29636250348) (Tr.node
    (17179869184, 29450585406) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516853223) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30014788766) (Tr.node
    (17179869184, 29488275603) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552836449) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421901041) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525355174)`. -/
def tailBranch112239 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525355174) (Tr.node (17179869184, 31061491910) (Tr.node (17179869184,
    30141957679) (Tr.node (17179869184, 29595969413) (Tr.node (17179869184, 29449368524) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503159822) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802500438) (Tr.node (17179869184, 29462627504) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525116900) .nil .nil) .nil))) tailBranch112238

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112253 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30468449644) (Tr.node (17179869184, 29635817455) (Tr.node
    (17179869184, 29450573850) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516808954) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30014327829) (Tr.node
    (17179869184, 29488255654) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552831671) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421796522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525350338)`. -/
def tailBranch112254 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525350338) (Tr.node (17179869184, 31061185174) (Tr.node (17179869184,
    30141904866) (Tr.node (17179869184, 29595823116) (Tr.node (17179869184, 29449345887) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503158909) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29802068757) (Tr.node (17179869184, 29462539506) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525100700) .nil .nil) .nil))) tailBranch112253

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112268 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30465414163) (Tr.node (17179869184, 29635384687) (Tr.node
    (17179869184, 29450562295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516764692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013867082) (Tr.node
    (17179869184, 29488235708) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552826894) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421692016) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33525345514)`. -/
def tailBranch112269 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33525345514) (Tr.node (17179869184, 31060878780) (Tr.node (17179869184,
    30141852081) (Tr.node (17179869184, 29595676856) (Tr.node (17179869184, 29449323252) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503157997) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29801637222) (Tr.node (17179869184, 29462451521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525084503) .nil .nil) .nil))) tailBranch112268

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112283 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30462862419) (Tr.node (17179869184, 29635000010) (Tr.node
    (17179869184, 29450553105) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516727948) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013488763) (Tr.node
    (17179869184, 29488211471) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552817956) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421587522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524462047)`. -/
def tailBranch112284 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524462047) (Tr.node (17179869184, 31060806251) (Tr.node (17179869184,
    30141832736) (Tr.node (17179869184, 29595530633) (Tr.node (17179869184, 29449297340) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503155829) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29801140852) (Tr.node (17179869184, 29462371041) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525073345) .nil .nil) .nil))) tailBranch112283

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112298 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30459831599) (Tr.node (17179869184, 29634567507) (Tr.node
    (17179869184, 29450546010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516683704) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30013184696) (Tr.node
    (17179869184, 29488182528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552809019) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421476739) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524457603)`. -/
def tailBranch112299 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524457603) (Tr.node (17179869184, 31060500888) (Tr.node (17179869184,
    30141813401) (Tr.node (17179869184, 29595360195) (Tr.node (17179869184, 29449274710) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503151874) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29800575160) (Tr.node (17179869184, 29462283082) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525066288) .nil .nil) .nil))) tailBranch112298

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112313 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30456281281) (Tr.node (17179869184, 29634084405) (Tr.node
    (17179869184, 29450536823) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516646972) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012946727) (Tr.node
    (17179869184, 29488148462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552794634) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421359487) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524453171)`. -/
def tailBranch112314 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524453171) (Tr.node (17179869184, 31059803242) (Tr.node (17179869184,
    30141811044) (Tr.node (17179869184, 29595189799) (Tr.node (17179869184, 29449248805) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503145597) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29800079104) (Tr.node (17179869184, 29462187313) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525059233) .nil .nil) .nil))) tailBranch112313

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112328 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30452733477) (Tr.node (17179869184, 29633601444) (Tr.node
    (17179869184, 29450527637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516610247) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012708856) (Tr.node
    (17179869184, 29488114402) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552780253) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421242248) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33524448750)`. -/
def tailBranch112329 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33524448750) (Tr.node (17179869184, 31059106370) (Tr.node (17179869184,
    30141808687) (Tr.node (17179869184, 29595019447) (Tr.node (17179869184, 29449222903) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503139321) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29799583217) (Tr.node (17179869184, 29462091558) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525052179) .nil .nil) .nil))) tailBranch112328

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112343 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30449188182) (Tr.node (17179869184, 29633169287) (Tr.node
    (17179869184, 29450520544) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516566029) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012405220) (Tr.node
    (17179869184, 29488085470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552771320) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421131503) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523588741)`. -/
def tailBranch112344 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523588741) (Tr.node (17179869184, 31057860139) (Tr.node (17179869184,
    30141806333) (Tr.node (17179869184, 29594873354) (Tr.node (17179869184, 29449200281) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503133047) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29799152308) (Tr.node (17179869184, 29462003634) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525041033) .nil .nil) .nil))) tailBranch112343

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112358 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30446164872) (Tr.node (17179869184, 29632785085) (Tr.node
    (17179869184, 29450511361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516513628) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30012027869) (Tr.node
    (17179869184, 29488056543) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552766544) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29421027065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33523584673)`. -/
def tailBranch112359 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33523584673) (Tr.node (17179869184, 31057164290) (Tr.node (17179869184,
    30141803979) (Tr.node (17179869184, 29594749646) (Tr.node (17179869184, 29449174386) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503123921) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29798721544) (Tr.node (17179869184, 29461907907) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525029889) .nil .nil) .nil))) tailBranch112358

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112373 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30442624968) (Tr.node (17179869184, 29632445993) (Tr.node
    (17179869184, 29450504269) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516469426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30011650671) (Tr.node
    (17179869184, 29488032324) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552764633) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420916347) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33522482480)`. -/
def tailBranch112374 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33522482480) (Tr.node (17179869184, 31056858892) (Tr.node (17179869184,
    30141802242) (Tr.node (17179869184, 29594625969) (Tr.node (17179869184, 29449144997) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503111411) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29798351119) (Tr.node (17179869184, 29461812193) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525022838) .nil .nil) .nil))) tailBranch112373

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112388 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30439087563) (Tr.node (17179869184, 29632107000) (Tr.node
    (17179869184, 29450497178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516425231) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30011273629) (Tr.node
    (17179869184, 29488008108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552762722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420805641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33521383094)`. -/
def tailBranch112389 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33521383094) (Tr.node (17179869184, 31056553832) (Tr.node (17179869184,
    30141800506) (Tr.node (17179869184, 29594502323) (Tr.node (17179869184, 29449115612) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503098904) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797980818) (Tr.node (17179869184, 29461716493) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525015788) .nil .nil) .nil))) tailBranch112388

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112403 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30434994455) (Tr.node (17179869184, 29631768104) (Tr.node
    (17179869184, 29450491908) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516372862) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010815074) (Tr.node
    (17179869184, 29487988180) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552760811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420701238) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33517279116)`. -/
def tailBranch112404 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33517279116) (Tr.node (17179869184, 31055861322) (Tr.node (17179869184,
    30141783162) (Tr.node (17179869184, 29594399172) (Tr.node (17179869184, 29449086231) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503086399) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797550535) (Tr.node (17179869184, 29461612666) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29525004653) .nil .nil) .nil))) tailBranch112403

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112418 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30430305992) (Tr.node (17179869184, 29631384386) (Tr.node
    (17179869184, 29450488188) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516328682) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010438308) (Tr.node
    (17179869184, 29487963972) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552756041) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420596848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33508290021)`. -/
def tailBranch112419 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33508290021) (Tr.node (17179869184, 31055556593) (Tr.node (17179869184,
    30141781424) (Tr.node (17179869184, 29594296048) (Tr.node (17179869184, 29449060347) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503077278) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29797055813) (Tr.node (17179869184, 29461508853) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524997605) .nil .nil) .nil))) tailBranch112418

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112433 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30426218245) (Tr.node (17179869184, 29631045673) (Tr.node
    (17179869184, 29450482919) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516276333) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30010135247) (Tr.node
    (17179869184, 29487944050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552751273) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420486182) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33492563925)`. -/
def tailBranch112434 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33492563925) (Tr.node (17179869184, 31055482342) (Tr.node (17179869184,
    30141779099) (Tr.node (17179869184, 29594211544) (Tr.node (17179869184, 29449034466) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503068157) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29796492207) (Tr.node (17179869184, 29461413191) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524993714) .nil .nil) .nil))) tailBranch112433

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112448 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30422133375) (Tr.node (17179869184, 29630707058) (Tr.node
    (17179869184, 29450477651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516223994) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009832310) (Tr.node
    (17179869184, 29487924130) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552746505) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420375530) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33476877491)`. -/
def tailBranch112449 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33476877491) (Tr.node (17179869184, 31055408174) (Tr.node (17179869184,
    30141776775) (Tr.node (17179869184, 29594127061) (Tr.node (17179869184, 29449008589) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503059039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29795928791) (Tr.node (17179869184, 29461317543) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524989823) .nil .nil) .nil))) tailBranch112448

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112463 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30418051379) (Tr.node (17179869184, 29630410595) (Tr.node
    (17179869184, 29450473932) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516171664) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009456070) (Tr.node
    (17179869184, 29487908076) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552737599) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420271174) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33467927060)`. -/
def tailBranch112464 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33467927060) (Tr.node (17179869184, 31055334086) (Tr.node (17179869184,
    30141757743) (Tr.node (17179869184, 29594059331) (Tr.node (17179869184, 29448979224) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503052768) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29795292103) (Tr.node (17179869184, 29461229709) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524982781) .nil .nil) .nil))) tailBranch112463

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112478 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30413972253) (Tr.node (17179869184, 29630153461) (Tr.node
    (17179869184, 29450468666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516127512) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30009153353) (Tr.node
    (17179869184, 29487895470) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552732833) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420172930) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33452338459)`. -/
def tailBranch112479 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33452338459) (Tr.node (17179869184, 31055031708) (Tr.node (17179869184,
    30141755418) (Tr.node (17179869184, 29593974896) (Tr.node (17179869184, 29448953352) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503046499) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29794729044) (Tr.node (17179869184, 29461149354) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524971662) .nil .nil) .nil))) tailBranch112478

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112493 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30410449608) (Tr.node (17179869184, 29629932838) (Tr.node
    (17179869184, 29450464948) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516090841) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008777451) (Tr.node
    (17179869184, 29487882866) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552723932) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29420074697) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33443418484)`. -/
def tailBranch112494 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33443418484) (Tr.node (17179869184, 31054957617) (Tr.node (17179869184,
    30141753093) (Tr.node (17179869184, 29593907196) (Tr.node (17179869184, 29448923994) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503037386) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29794235046) (Tr.node (17179869184, 29461061546) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524955541) .nil .nil) .nil))) tailBranch112493

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112508 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30406929435) (Tr.node (17179869184, 29629712279) (Tr.node
    (17179869184, 29450461230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516054176) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008401704) (Tr.node
    (17179869184, 29487870264) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552715034) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419976475) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33434520781)`. -/
def tailBranch112509 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33434520781) (Tr.node (17179869184, 31054883608) (Tr.node (17179869184,
    30141750769) (Tr.node (17179869184, 29593839513) (Tr.node (17179869184, 29448894640) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503028274) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29793741214) (Tr.node (17179869184, 29460973750) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524939423) .nil .nil) .nil))) tailBranch112508

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112523 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30403411732) (Tr.node (17179869184, 29629455388) (Tr.node
    (17179869184, 29450457513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516024293) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30008099300) (Tr.node
    (17179869184, 29487860690) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552710269) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419872171) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33430401233)`. -/
def tailBranch112524 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33430401233) (Tr.node (17179869184, 31054582889) (Tr.node (17179869184,
    30141749064) (Tr.node (17179869184, 29593786704) (Tr.node (17179869184, 29448868778) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503015791) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29793247549) (Tr.node (17179869184, 29460878176) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524928309) .nil .nil) .nil))) tailBranch112523

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112538 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30400407609) (Tr.node (17179869184, 29629198572) (Tr.node
    (17179869184, 29450455075) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29516000497) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007797020) (Tr.node
    (17179869184, 29487848092) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552701375) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419761601) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33429232313)`. -/
def tailBranch112539 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33429232313) (Tr.node (17179869184, 31053903738) (Tr.node (17179869184,
    30141731983) (Tr.node (17179869184, 29593746921) (Tr.node (17179869184, 29448842918) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503006682) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29792818300) (Tr.node (17179869184, 29460790404) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524912199) .nil .nil) .nil))) tailBranch112538

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112553 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30397875926) (Tr.node (17179869184, 29628941829) (Tr.node
    (17179869184, 29450451359) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515982094) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007421796) (Tr.node
    (17179869184, 29487832056) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552696612) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419651045) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33425142671)`. -/
def tailBranch112554 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33425142671) (Tr.node (17179869184, 31053603345) (Tr.node (17179869184,
    30141683581) (Tr.node (17179869184, 29593707148) (Tr.node (17179869184, 29448813576) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29503000415) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29792324990) (Tr.node (17179869184, 29460694858) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524901088) .nil .nil) .nil))) tailBranch112553

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112568 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30395346015) (Tr.node (17179869184, 29628685161) (Tr.node
    (17179869184, 29450447644) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515963695) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30007046724) (Tr.node
    (17179869184, 29487816023) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552691850) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419540501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33421063140)`. -/
def tailBranch112569 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33421063140) (Tr.node (17179869184, 31053303281) (Tr.node (17179869184,
    30141635204) (Tr.node (17179869184, 29593667385) (Tr.node (17179869184, 29448784237) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502994150) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791831847) (Tr.node (17179869184, 29460599325) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524889980) .nil .nil) .nil))) tailBranch112568

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112583 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30393246985) (Tr.node (17179869184, 29628464878) (Tr.node
    (17179869184, 29450445206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515945298) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006744757) (Tr.node
    (17179869184, 29487796139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552689937) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419436243) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33416993669)`. -/
def tailBranch112584 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33416993669) (Tr.node (17179869184, 31052627338) (Tr.node (17179869184,
    30141539662) (Tr.node (17179869184, 29593614640) (Tr.node (17179869184, 29448754902) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502990196) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791402990) (Tr.node (17179869184, 29460511588) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524878874) .nil .nil) .nil))) tailBranch112583

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112598 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30390720925) (Tr.node (17179869184, 29628278184) (Tr.node
    (17179869184, 29450443777) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515926905) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006370022) (Tr.node
    (17179869184, 29487776259) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552689596) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419338084) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33415821275)`. -/
def tailBranch112599 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33415821275) (Tr.node (17179869184, 31051952131) (Tr.node (17179869184,
    30141381134) (Tr.node (17179869184, 29593547091) (Tr.node (17179869184, 29448729054) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502983933) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29791033894) (Tr.node (17179869184, 29460431314) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524871837) .nil .nil) .nil))) tailBranch112598

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112613 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30388196630) (Tr.node (17179869184, 29628091543) (Tr.node
    (17179869184, 29450442349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515913206) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30006068273) (Tr.node
    (17179869184, 29487752117) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552687684) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419245840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33411780977)`. -/
def tailBranch112614 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33411780977) (Tr.node (17179869184, 31051652392) (Tr.node (17179869184,
    30141143846) (Tr.node (17179869184, 29593494369) (Tr.node (17179869184, 29448706472) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502977671) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29790605347) (Tr.node (17179869184, 29460358168) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524867943) .nil .nil) .nil))) tailBranch112613

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112628 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30385674096) (Tr.node (17179869184, 29627904955) (Tr.node
    (17179869184, 29450440921) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515899510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005766647) (Tr.node
    (17179869184, 29487727979) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552685773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419153607) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33407750569)`. -/
def tailBranch112629 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33407750569) (Tr.node (17179869184, 31051352979) (Tr.node (17179869184,
    30140906680) (Tr.node (17179869184, 29593441660) (Tr.node (17179869184, 29448683894) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502971410) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29790176944) (Tr.node (17179869184, 29460285033) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524864050) .nil .nil) .nil))) tailBranch112628

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112643 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30383580070) (Tr.node (17179869184, 29627718421) (Tr.node
    (17179869184, 29450440233) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515889815) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005465144) (Tr.node
    (17179869184, 29487699170) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552681020) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29419067102) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406576970)`. -/
def tailBranch112644 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406576970) (Tr.node (17179869184, 31050680944) (Tr.node (17179869184,
    30140575131) (Tr.node (17179869184, 29593388964) (Tr.node (17179869184, 29448664359) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502962315) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29789684743) (Tr.node (17179869184, 29460211907) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524857019) .nil .nil) .nil))) tailBranch112643

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112658 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30381874177) (Tr.node (17179869184, 29627498495) (Tr.node
    (17179869184, 29450439546) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515876124) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30005228577) (Tr.node
    (17179869184, 29487665277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552672155) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418974891) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33406550215)`. -/
def tailBranch112659 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33406550215) (Tr.node (17179869184, 31049488970) (Tr.node (17179869184,
    30140338164) (Tr.node (17179869184, 29593349243) (Tr.node (17179869184, 29448647647) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502949860) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29789192708) (Tr.node (17179869184, 29460145574) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524853127) .nil .nil) .nil))) tailBranch112658

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112673 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30380516212) (Tr.node (17179869184, 29627278632) (Tr.node
    (17179869184, 29450439331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515866432) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004927347) (Tr.node
    (17179869184, 29487636475) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552657908) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418876793) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33405387139)`. -/
def tailBranch112674 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33405387139) (Tr.node (17179869184, 31047630696) (Tr.node (17179869184,
    30140179861) (Tr.node (17179869184, 29593296577) (Tr.node (17179869184, 29448630938) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502940767) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29788632541) (Tr.node (17179869184, 29460085699) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524851453) .nil .nil) .nil))) tailBranch112673

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112688 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30379159191) (Tr.node (17179869184, 29627058832) (Tr.node
    (17179869184, 29450439116) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515856741) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004626239) (Tr.node
    (17179869184, 29487607678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552643664) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418778707) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33404226882)`. -/
def tailBranch112689 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33404226882) (Tr.node (17179869184, 31045774432) (Tr.node (17179869184,
    30140021639) (Tr.node (17179869184, 29593243925) (Tr.node (17179869184, 29448614230) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502931676) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29788072563) (Tr.node (17179869184, 29460025833) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849779) .nil .nil) .nil))) tailBranch112688

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112703 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30377457368) (Tr.node (17179869184, 29626872485) (Tr.node
    (17179869184, 29450438901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515843060) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004389911) (Tr.node
    (17179869184, 29487583555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552629424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418674554) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33400289430)`. -/
def tailBranch112704 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33400289430) (Tr.node (17179869184, 31043920174) (Tr.node (17179869184,
    30139926151) (Tr.node (17179869184, 29593204227) (Tr.node (17179869184, 29448600124) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502919228) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29787580979) (Tr.node (17179869184, 29459959529) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849399) .nil .nil) .nil))) tailBranch112703

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112718 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30375372311) (Tr.node (17179869184, 29626652821) (Tr.node
    (17179869184, 29450438892) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515824703) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004210483) (Tr.node
    (17179869184, 29487554768) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552620563) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418576489) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33396361476)`. -/
def tailBranch112719 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33396361476) (Tr.node (17179869184, 31041257871) (Tr.node (17179869184,
    30139830712) (Tr.node (17179869184, 29593175653) (Tr.node (17179869184, 29448583421) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502902898) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29787153296) (Tr.node (17179869184, 29459899679) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849020) .nil .nil) .nil))) tailBranch112718

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112733 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30373672598) (Tr.node (17179869184, 29626397124) (Tr.node
    (17179869184, 29450438820) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515806348) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30004080093) (Tr.node
    (17179869184, 29487530651) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552615811) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418484328) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33388058916)`. -/
def tailBranch112734 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33388058916) (Tr.node (17179869184, 31038598438) (Tr.node (17179869184,
    30139782166) (Tr.node (17179869184, 29593135978) (Tr.node (17179869184, 29448563903) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502890454) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29786725756) (Tr.node (17179869184, 29459845950) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849017) .nil .nil) .nil))) tailBranch112733

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112748 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30371974066) (Tr.node (17179869184, 29626141500) (Tr.node
    (17179869184, 29450438749) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515787998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003949757) (Tr.node
    (17179869184, 29487506539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552611059) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418392178) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33379776290)`. -/
def tailBranch112749 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33379776290) (Tr.node (17179869184, 31035941870) (Tr.node (17179869184,
    30139733645) (Tr.node (17179869184, 29593096313) (Tr.node (17179869184, 29448544387) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502878011) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29786298360) (Tr.node (17179869184, 29459792229) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849013) .nil .nil) .nil))) tailBranch112748

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112763 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30369893907) (Tr.node (17179869184, 29625847152) (Tr.node
    (17179869184, 29450438349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515769650) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003770590) (Tr.node
    (17179869184, 29487482430) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552602206) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418305746) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33365563958)`. -/
def tailBranch112764 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33365563958) (Tr.node (17179869184, 31034093219) (Tr.node (17179869184,
    30139685149) (Tr.node (17179869184, 29593043743) (Tr.node (17179869184, 29448521839) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502861690) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785930301) (Tr.node (17179869184, 29459744296) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524849009) .nil .nil) .nil))) tailBranch112763

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112778 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30368197478) (Tr.node (17179869184, 29625591664) (Tr.node
    (17179869184, 29450438277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515745949) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003591495) (Tr.node
    (17179869184, 29487453662) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552587990) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418224847) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33357308624)`. -/
def tailBranch112779 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33357308624) (Tr.node (17179869184, 31031443303) (Tr.node (17179869184,
    30139589989) (Tr.node (17179869184, 29593004095) (Tr.node (17179869184, 29448496039) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502845372) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785617109) (Tr.node (17179869184, 29459696369) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848463) .nil .nil) .nil))) tailBranch112778

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112793 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30366845237) (Tr.node (17179869184, 29625372265) (Tr.node
    (17179869184, 29450438206) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515716212) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003355914) (Tr.node
    (17179869184, 29487419825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552579140) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418138435) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33353385190)`. -/
def tailBranch112794 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33353385190) (Tr.node (17179869184, 31028796232) (Tr.node (17179869184,
    30139541523) (Tr.node (17179869184, 29592951555) (Tr.node (17179869184, 29448473496) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502824654) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29785304023) (Tr.node (17179869184, 29459648449) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848459) .nil .nil) .nil))) tailBranch112793

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112808 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30365493933) (Tr.node (17179869184, 29625152929) (Tr.node
    (17179869184, 29450438134) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515686480) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30003120427) (Tr.node
    (17179869184, 29487385994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552570292) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29418052034) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33349471087)`. -/
def tailBranch112809 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33349471087) (Tr.node (17179869184, 31026152000) (Tr.node (17179869184,
    30139493081) (Tr.node (17179869184, 29592899029) (Tr.node (17179869184, 29448450956) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502803939) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784991042) (Tr.node (17179869184, 29459600536) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848455) .nil .nil) .nil))) tailBranch112808

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112823 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30364143563) (Tr.node (17179869184, 29624897681) (Tr.node
    (17179869184, 29450437735) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515650034) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002941508) (Tr.node
    (17179869184, 29487346687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552556087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417965642) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33348275632)`. -/
def tailBranch112824 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33348275632) (Tr.node (17179869184, 31022569011) (Tr.node (17179869184,
    30139398123) (Tr.node (17179869184, 29592846515) (Tr.node (17179869184, 29448431451) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502787627) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784728405) (Tr.node (17179869184, 29459546856) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848078) .nil .nil) .nil))) tailBranch112823

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112838 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30363097187) (Tr.node (17179869184, 29624603824) (Tr.node
    (17179869184, 29450436740) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515620312) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002811361) (Tr.node
    (17179869184, 29487307385) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552541886) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417884779) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33344388300)`. -/
def tailBranch112839 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33344388300) (Tr.node (17179869184, 31017907401) (Tr.node (17179869184,
    30139349711) (Tr.node (17179869184, 29592806898) (Tr.node (17179869184, 29448408916) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502775193) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784511670) (Tr.node (17179869184, 29459498956) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848074) .nil .nil) .nil))) tailBranch112838

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112853 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30362315753) (Tr.node (17179869184, 29624348712) (Tr.node
    (17179869184, 29450434886) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515583880) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002722211) (Tr.node
    (17179869184, 29487262200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552521072) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417798408) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33340510147)`. -/
def tailBranch112854 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33340510147) (Tr.node (17179869184, 31014330992) (Tr.node (17179869184,
    30139254877) (Tr.node (17179869184, 29592754414) (Tr.node (17179869184, 29448389415) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502766109) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784336407) (Tr.node (17179869184, 29459445292) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848070) .nil .nil) .nil))) tailBranch112853

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112868 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30361534858) (Tr.node (17179869184, 29624093673) (Tr.node
    (17179869184, 29450433032) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515547454) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002633097) (Tr.node
    (17179869184, 29487217022) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552500263) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417712047) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33336641130)`. -/
def tailBranch112869 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33336641130) (Tr.node (17179869184, 31010758401) (Tr.node (17179869184,
    30139160091) (Tr.node (17179869184, 29592701943) (Tr.node (17179869184, 29448369917) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502757027) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29784161202) (Tr.node (17179869184, 29459391636) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524848066) .nil .nil) .nil))) tailBranch112868

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112883 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30360754502) (Tr.node (17179869184, 29623800090) (Tr.node
    (17179869184, 29450432038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515503642) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002503144) (Tr.node
    (17179869184, 29487165555) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552471589) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417620000) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33332781206)`. -/
def tailBranch112884 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33332781206) (Tr.node (17179869184, 31008123646) (Tr.node (17179869184,
    30139003561) (Tr.node (17179869184, 29592662349) (Tr.node (17179869184, 29448347391) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502747947) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783944715) (Tr.node (17179869184, 29459343754) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847689) .nil .nil) .nil))) tailBranch112883

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112898 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30359974684) (Tr.node (17179869184, 29623465278) (Tr.node
    (17179869184, 29450431638) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515467228) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002414087) (Tr.node
    (17179869184, 29487114096) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552450788) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417533659) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33331581828)`. -/
def tailBranch112899 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33331581828) (Tr.node (17179869184, 31006282673) (Tr.node (17179869184,
    30138847110) (Tr.node (17179869184, 29592609908) (Tr.node (17179869184, 29448321622) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502741689) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783769614) (Tr.node (17179869184, 29459301317) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847686) .nil .nil) .nil))) tailBranch112898

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112913 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30359420019) (Tr.node (17179869184, 29623171852) (Tr.node
    (17179869184, 29450431238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515430821) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002325067) (Tr.node
    (17179869184, 29487055941) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552422128) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417447327) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33327747910)`. -/
def tailBranch112914 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33327747910) (Tr.node (17179869184, 31003654443) (Tr.node (17179869184,
    30138613678) (Tr.node (17179869184, 29592542825) (Tr.node (17179869184, 29448295856) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502732612) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783631490) (Tr.node (17179869184, 29459258886) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524847142) .nil .nil) .nil))) tailBranch112913

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112928 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30358865737) (Tr.node (17179869184, 29622878510) (Tr.node
    (17179869184, 29450430838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515394420) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002236082) (Tr.node
    (17179869184, 29486997796) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552393475) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417361006) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33323922939)`. -/
def tailBranch112929 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33323922939) (Tr.node (17179869184, 31001029008) (Tr.node (17179869184,
    30138380364) (Tr.node (17179869184, 29592475759) (Tr.node (17179869184, 29448270093) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502723536) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783493413) (Tr.node (17179869184, 29459216462) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524846599) .nil .nil) .nil))) tailBranch112928

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112943 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30358497872) (Tr.node (17179869184, 29622585251) (Tr.node
    (17179869184, 29450430767) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515350644) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002106393) (Tr.node
    (17179869184, 29486932551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552364829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417269003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322723151)`. -/
def tailBranch112944 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322723151) (Tr.node (17179869184, 30999192376) (Tr.node (17179869184,
    30138224082) (Tr.node (17179869184, 29592392268) (Tr.node (17179869184, 29448244333) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502717281) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783355382) (Tr.node (17179869184, 29459168609) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524844606) .nil .nil) .nil))) tailBranch112943

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112958 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357944493) (Tr.node (17179869184, 29622330585) (Tr.node
    (17179869184, 29450430367) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515306875) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30002017465) (Tr.node
    (17179869184, 29486859799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552327080) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417177012) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322666058)`. -/
def tailBranch112959 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322666058) (Tr.node (17179869184, 30998002771) (Tr.node (17179869184,
    30137991048) (Tr.node (17179869184, 29592308797) (Tr.node (17179869184, 29448221820) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502713322) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783249885) (Tr.node (17179869184, 29459115005) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524840253) .nil .nil) .nil))) tailBranch112958

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112973 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357577019) (Tr.node (17179869184, 29622037505) (Tr.node
    (17179869184, 29450429374) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515270492) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001961608) (Tr.node
    (17179869184, 29486787058) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552289340) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417090719) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33322289677)`. -/
def tailBranch112974 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33322289677) (Tr.node (17179869184, 30996170789) (Tr.node (17179869184,
    30137666084) (Tr.node (17179869184, 29592207123) (Tr.node (17179869184, 29448202334) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502711136) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783172539) (Tr.node (17179869184, 29459067166) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524832632) .nil .nil) .nil))) tailBranch112973

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch112988 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30357209797) (Tr.node (17179869184, 29621744509) (Tr.node
    (17179869184, 29450428382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515234115) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001905773) (Tr.node
    (17179869184, 29486714329) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552251608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29417004436) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33321914165)`. -/
def tailBranch112989 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33321914165) (Tr.node (17179869184, 30994340747) (Tr.node (17179869184,
    30137341284) (Tr.node (17179869184, 29592105474) (Tr.node (17179869184, 29448182851) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502708951) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783095219) (Tr.node (17179869184, 29459019333) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524825013) .nil .nil) .nil))) tailBranch112988

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113003 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30356657837) (Tr.node (17179869184, 29621410451) (Tr.node
    (17179869184, 29450427982) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515197745) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001875317) (Tr.node
    (17179869184, 29486633692) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552222981) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416918164) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33319787380)`. -/
def tailBranch113004 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33319787380) (Tr.node (17179869184, 30992512641) (Tr.node (17179869184,
    30136909534) (Tr.node (17179869184, 29591983848) (Tr.node (17179869184, 29448166176) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502704995) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29783041659) (Tr.node (17179869184, 29458965753) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524817395) .nil .nil) .nil))) tailBranch113003

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113018 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30356106255) (Tr.node (17179869184, 29621032663) (Tr.node
    (17179869184, 29450427911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515154012) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001819539) (Tr.node
    (17179869184, 29486560983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552202200) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416837404) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33314497303)`. -/
def tailBranch113019 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33314497303) (Tr.node (17179869184, 30991326247) (Tr.node (17179869184,
    30136585013) (Tr.node (17179869184, 29591862252) (Tr.node (17179869184, 29448146698) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502701039) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782964399) (Tr.node (17179869184, 29458906102) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524813044) .nil .nil) .nil))) tailBranch113018

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113033 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30355739560) (Tr.node (17179869184, 29620698782) (Tr.node
    (17179869184, 29450427511) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515117653) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001789100) (Tr.node
    (17179869184, 29486488285) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552188009) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416761974) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33304651422)`. -/
def tailBranch113034 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33304651422) (Tr.node (17179869184, 30990642460) (Tr.node (17179869184,
    30136260658) (Tr.node (17179869184, 29591718910) (Tr.node (17179869184, 29448130027) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502698854) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782910869) (Tr.node (17179869184, 29458852536) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524808694) .nil .nil) .nil))) tailBranch113033

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113048 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30355373117) (Tr.node (17179869184, 29620364997) (Tr.node
    (17179869184, 29450427112) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515081301) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001758672) (Tr.node
    (17179869184, 29486415599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552173821) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416686553) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33294828098)`. -/
def tailBranch113049 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33294828098) (Tr.node (17179869184, 30989959394) (Tr.node (17179869184,
    30135936467) (Tr.node (17179869184, 29591575604) (Tr.node (17179869184, 29448113357) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502696669) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782857356) (Tr.node (17179869184, 29458798978) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524804345) .nil .nil) .nil))) tailBranch113048

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113063 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354822945) (Tr.node (17179869184, 29620031307) (Tr.node
    (17179869184, 29450426713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515051639) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001702985) (Tr.node
    (17179869184, 29486335014) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552164966) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416616278) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33289556689)`. -/
def tailBranch113064 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33289556689) (Tr.node (17179869184, 30988777947) (Tr.node (17179869184,
    30135703961) (Tr.node (17179869184, 29591408789) (Tr.node (17179869184, 29448099275) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502694485) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782803861) (Tr.node (17179869184, 29458751175) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524802351) .nil .nil) .nil))) tailBranch113063

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113078 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354456890) (Tr.node (17179869184, 29619697712) (Tr.node
    (17179869184, 29450426641) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515027984) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001614491) (Tr.node
    (17179869184, 29486246127) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552160191) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416550965) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33279790070)`. -/
def tailBranch113079 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33279790070) (Tr.node (17179869184, 30987597742) (Tr.node (17179869184,
    30135380149) (Tr.node (17179869184, 29591265548) (Tr.node (17179869184, 29448085194) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502693548) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782769718) (Tr.node (17179869184, 29458708799) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524800357) .nil .nil) .nil))) tailBranch113078

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113093 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354237396) (Tr.node (17179869184, 29619405221) (Tr.node
    (17179869184, 29450426242) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29515009656) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001558837) (Tr.node
    (17179869184, 29486165566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552158245) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416485660) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33264182941)`. -/
def tailBranch113094 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33264182941) (Tr.node (17179869184, 30985786349) (Tr.node (17179869184,
    30135056500) (Tr.node (17179869184, 29591122343) (Tr.node (17179869184, 29448068532) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502691365) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782716266) (Tr.node (17179869184, 29458671521) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524798364) .nil .nil) .nil))) tailBranch113093

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113108 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30354018052) (Tr.node (17179869184, 29619112813) (Tr.node
    (17179869184, 29450425843) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514991331) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001503205) (Tr.node
    (17179869184, 29486085017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552156299) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416420362) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33248611244)`. -/
def tailBranch113109 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33248611244) (Tr.node (17179869184, 30983976858) (Tr.node (17179869184,
    30134733015) (Tr.node (17179869184, 29590979174) (Tr.node (17179869184, 29448051871) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502689182) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782662831) (Tr.node (17179869184, 29458634249) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524796372) .nil .nil) .nil))) tailBranch113108

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113123 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30353652971) (Tr.node (17179869184, 29618779527) (Tr.node
    (17179869184, 29450425771) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514967692) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001472796) (Tr.node
    (17179869184, 29485996173) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155933) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416350121) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33233074816)`. -/
def tailBranch113124 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33233074816) (Tr.node (17179869184, 30982799184) (Tr.node (17179869184,
    30134303473) (Tr.node (17179869184, 29590836041) (Tr.node (17179869184, 29448032413) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502688246) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782585812) (Tr.node (17179869184, 29458601745) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524794379) .nil .nil) .nil))) tailBranch113123

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113138 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30353105501) (Tr.node (17179869184, 29618487274) (Tr.node
    (17179869184, 29450425372) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514944056) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001460038) (Tr.node
    (17179869184, 29485898631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155899) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416284838) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33210438793)`. -/
def tailBranch113139 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33210438793) (Tr.node (17179869184, 30981622743) (Tr.node (17179869184,
    30133980265) (Tr.node (17179869184, 29590714645) (Tr.node (17179869184, 29448015756) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502686064) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782480927) (Tr.node (17179869184, 29458569246) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524792388) .nil .nil) .nil))) tailBranch113138

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113153 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30352558404) (Tr.node (17179869184, 29618233339) (Tr.node
    (17179869184, 29450424382) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514925739) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001457379) (Tr.node
    (17179869184, 29485809812) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155533) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416224331) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33179412200)`. -/
def tailBranch113154 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33179412200) (Tr.node (17179869184, 30979820390) (Tr.node (17179869184,
    30133748211) (Tr.node (17179869184, 29590571588) (Tr.node (17179869184, 29448001683) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502683882) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782403950) (Tr.node (17179869184, 29458541188) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524788048) .nil .nil) .nil))) tailBranch113153

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113168 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30352011679) (Tr.node (17179869184, 29617979476) (Tr.node
    (17179869184, 29450423392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514907426) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001454721) (Tr.node
    (17179869184, 29485721007) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416163830) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33148455408)`. -/
def tailBranch113169 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33148455408) (Tr.node (17179869184, 30978019920) (Tr.node (17179869184,
    30133516274) (Tr.node (17179869184, 29590428567) (Tr.node (17179869184, 29447987611) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502681701) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782326999) (Tr.node (17179869184, 29458513133) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524783709) .nil .nil) .nil))) tailBranch113168

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113183 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30351246686) (Tr.node (17179869184, 29617761200) (Tr.node
    (17179869184, 29450422993) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514883805) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001452064) (Tr.node
    (17179869184, 29485640513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552155133) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416098571) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33125937026)`. -/
def tailBranch113184 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33125937026) (Tr.node (17179869184, 30976845997) (Tr.node (17179869184,
    30133193654) (Tr.node (17179869184, 29590262130) (Tr.node (17179869184, 29447973541) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502677756) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782273618) (Tr.node (17179869184, 29458485083) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524781717) .nil .nil) .nil))) tailBranch113183

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113198 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30350482212) (Tr.node (17179869184, 29617507492) (Tr.node
    (17179869184, 29450422595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514860189) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001439343) (Tr.node
    (17179869184, 29485551737) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552154768) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29416038084) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33110488313)`. -/
def tailBranch113199 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33110488313) (Tr.node (17179869184, 30975050005) (Tr.node (17179869184,
    30132765539) (Tr.node (17179869184, 29590119174) (Tr.node (17179869184, 29447961834) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502675576) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782220255) (Tr.node (17179869184, 29458452604) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524779726) .nil .nil) .nil))) tailBranch113198

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113213 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30349936330) (Tr.node (17179869184, 29617253857) (Tr.node
    (17179869184, 29450422523) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514830594) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001436685) (Tr.node
    (17179869184, 29485462974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552152829) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415972840) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33100758570)`. -/
def tailBranch113214 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33100758570) (Tr.node (17179869184, 30972501897) (Tr.node (17179869184,
    30132217157) (Tr.node (17179869184, 29589997904) (Tr.node (17179869184, 29447950129) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502674639) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782186140) (Tr.node (17179869184, 29458415374) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524775391) .nil .nil) .nil))) tailBranch113213

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113228 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30349390819) (Tr.node (17179869184, 29617000293) (Tr.node
    (17179869184, 29450422451) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514801005) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001434029) (Tr.node
    (17179869184, 29485374224) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552150890) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415907604) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33091050522)`. -/
def tailBranch113229 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33091050522) (Tr.node (17179869184, 30969956441) (Tr.node (17179869184,
    30131669052) (Tr.node (17179869184, 29589876663) (Tr.node (17179869184, 29447938426) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502673703) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782152037) (Tr.node (17179869184, 29458378150) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524771056) .nil .nil) .nil))) tailBranch113228

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113243 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30348628223) (Tr.node (17179869184, 29616708699) (Tr.node
    (17179869184, 29450422442) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514777399) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001433937) (Tr.node
    (17179869184, 29485293775) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552148952) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415847137) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33075732997)`. -/
def tailBranch113244 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33075732997) (Tr.node (17179869184, 30967413633) (Tr.node (17179869184,
    30130986095) (Tr.node (17179869184, 29589775305) (Tr.node (17179869184, 29447924364) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502671524) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782098741) (Tr.node (17179869184, 29458340931) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524769066) .nil .nil) .nil))) tailBranch113243

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113258 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30348083317) (Tr.node (17179869184, 29616455269) (Tr.node
    (17179869184, 29450422370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514759099) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001428937) (Tr.node
    (17179869184, 29485221218) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552148586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415791257) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33060449472)`. -/
def tailBranch113259 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33060449472) (Tr.node (17179869184, 30965622966) (Tr.node (17179869184,
    30130438478) (Tr.node (17179869184, 29589692043) (Tr.node (17179869184, 29447907727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502667585) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782064654) (Tr.node (17179869184, 29458308469) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524767075) .nil .nil) .nil))) tailBranch113258

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113273 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30347538780) (Tr.node (17179869184, 29616163853) (Tr.node
    (17179869184, 29450422361) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514740803) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001423939) (Tr.node
    (17179869184, 29485156141) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552146650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415739782) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33050783892)`. -/
def tailBranch113274 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33050783892) (Tr.node (17179869184, 30963834157) (Tr.node (17179869184,
    30130011155) (Tr.node (17179869184, 29589590741) (Tr.node (17179869184, 29447888299) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502665406) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29782011401) (Tr.node (17179869184, 29458271261) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524762745) .nil .nil) .nil))) tailBranch113273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113288 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30346994612) (Tr.node (17179869184, 29615872519) (Tr.node
    (17179869184, 29450422352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514722510) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001418944) (Tr.node
    (17179869184, 29485091075) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552144714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415688312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33041139671)`. -/
def tailBranch113289 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33041139671) (Tr.node (17179869184, 30962047202) (Tr.node (17179869184,
    30129584048) (Tr.node (17179869184, 29589489463) (Tr.node (17179869184, 29447868874) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502663227) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781958165) (Tr.node (17179869184, 29458234058) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524758415) .nil .nil) .nil))) tailBranch113288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113303 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30346234557) (Tr.node (17179869184, 29615581267) (Tr.node
    (17179869184, 29450422280) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514708844) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001401610) (Tr.node
    (17179869184, 29485026018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552139971) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415632452) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33035797925)`. -/
def tailBranch113304 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33035797925) (Tr.node (17179869184, 30959517453) (Tr.node (17179869184,
    30129157155) (Tr.node (17179869184, 29589406255) (Tr.node (17179869184, 29447846444) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502659291) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781924101) (Tr.node (17179869184, 29458191789) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524750848) .nil .nil) .nil))) tailBranch113303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113318 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30345222996) (Tr.node (17179869184, 29615328093) (Tr.node
    (17179869184, 29450421882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514699130) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001384283) (Tr.node
    (17179869184, 29484968030) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552135230) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415572024) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33033486242)`. -/
def tailBranch113319 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33033486242) (Tr.node (17179869184, 30956118072) (Tr.node (17179869184,
    30128835356) (Tr.node (17179869184, 29589305032) (Tr.node (17179869184, 29447824017) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502657113) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781870908) (Tr.node (17179869184, 29458149526) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524746519) .nil .nil) .nil))) tailBranch113318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113333 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30344463811) (Tr.node (17179869184, 29615110311) (Tr.node
    (17179869184, 29450421484) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514689417) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001379286) (Tr.node
    (17179869184, 29484902994) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552126451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415516176) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33028175929)`. -/
def tailBranch113334 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33028175929) (Tr.node (17179869184, 30953592718) (Tr.node (17179869184,
    30128408948) (Tr.node (17179869184, 29589221860) (Tr.node (17179869184, 29447798370) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502653178) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781817732) (Tr.node (17179869184, 29458112337) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524744529) .nil .nil) .nil))) tailBranch113333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113348 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30343705138) (Tr.node (17179869184, 29614892590) (Tr.node
    (17179869184, 29450421087) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514679707) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001374291) (Tr.node
    (17179869184, 29484837968) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552117674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415460335) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33022877248)`. -/
def tailBranch113349 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33022877248) (Tr.node (17179869184, 30951069972) (Tr.node (17179869184,
    30127982754) (Tr.node (17179869184, 29589138709) (Tr.node (17179869184, 29447772727) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502649244) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781764574) (Tr.node (17179869184, 29458075154) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524742539) .nil .nil) .nil))) tailBranch113348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113363 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30343162139) (Tr.node (17179869184, 29614707561) (Tr.node
    (17179869184, 29450420689) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514669998) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001374195) (Tr.node
    (17179869184, 29484765495) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552112935) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415404501) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33013391592)`. -/
def tailBranch113364 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33013391592) (Tr.node (17179869184, 30949288737) (Tr.node (17179869184,
    30127661341) (Tr.node (17179869184, 29589055579) (Tr.node (17179869184, 29447743649) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502647066) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781730539) (Tr.node (17179869184, 29458042719) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524741990) .nil .nil) .nil))) tailBranch113363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113378 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30342404646) (Tr.node (17179869184, 29614552550) (Tr.node
    (17179869184, 29450420617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514656347) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371594) (Tr.node
    (17179869184, 29484700488) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552108196) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415348673) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33008108202)`. -/
def tailBranch113379 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33008108202) (Tr.node (17179869184, 30948119170) (Tr.node (17179869184,
    30127235631) (Tr.node (17179869184, 29588954470) (Tr.node (17179869184, 29447718012) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502646130) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781677423) (Tr.node (17179869184, 29458014705) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524740002) .nil .nil) .nil))) tailBranch113378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113393 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30341862246) (Tr.node (17179869184, 29614424888) (Tr.node
    (17179869184, 29450420608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514638086) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371498) (Tr.node
    (17179869184, 29484628038) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552106259) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415288281) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 33002836309)`. -/
def tailBranch113394 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 33002836309) (Tr.node (17179869184, 30947432225) (Tr.node (17179869184,
    30126691119) (Tr.node (17179869184, 29588871377) (Tr.node (17179869184, 29447688942) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645918) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781601014) (Tr.node (17179869184, 29457990790) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524738013) .nil .nil) .nil))) tailBranch113393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113408 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30341320212) (Tr.node (17179869184, 29614297261) (Tr.node
    (17179869184, 29450420599) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514619828) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001371403) (Tr.node
    (17179869184, 29484555600) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552104322) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415227896) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32997575865)`. -/
def tailBranch113409 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32997575865) (Tr.node (17179869184, 30946745985) (Tr.node (17179869184,
    30126146880) (Tr.node (17179869184, 29588788303) (Tr.node (17179869184, 29447659876) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645706) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781524632) (Tr.node (17179869184, 29457966877) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524736026) .nil .nil) .nil))) tailBranch113408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113423 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30340778542) (Tr.node (17179869184, 29614194303) (Tr.node
    (17179869184, 29450420392) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514606183) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366435) (Tr.node
    (17179869184, 29484490620) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552102386) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415162770) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32988203348)`. -/
def tailBranch113424 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32988203348) (Tr.node (17179869184, 30945581141) (Tr.node (17179869184,
    30125721697) (Tr.node (17179869184, 29588721463) (Tr.node (17179869184, 29447627164) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645494) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781420772) (Tr.node (17179869184, 29457946736) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524735476) .nil .nil) .nil))) tailBranch113423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113438 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30340023557) (Tr.node (17179869184, 29614066756) (Tr.node
    (17179869184, 29450419723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514587932) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366339) (Tr.node
    (17179869184, 29484425649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552097654) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415092726) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32982958025)`. -/
def tailBranch113439 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32982958025) (Tr.node (17179869184, 30943813175) (Tr.node (17179869184,
    30125296727) (Tr.node (17179869184, 29588654640) (Tr.node (17179869184, 29447590593) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645492) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781344431) (Tr.node (17179869184, 29457930042) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734927) .nil .nil) .nil))) tailBranch113438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113453 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30339482484) (Tr.node (17179869184, 29613963850) (Tr.node
    (17179869184, 29450418331) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514564410) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366243) (Tr.node
    (17179869184, 29484353246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552095718) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29415027614) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32973636069)`. -/
def tailBranch113454 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32973636069) (Tr.node (17179869184, 30942047022) (Tr.node (17179869184,
    30124975939) (Tr.node (17179869184, 29588571637) (Tr.node (17179869184, 29447549947) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502645185) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781240650) (Tr.node (17179869184, 29457913350) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734921) .nil .nil) .nil))) tailBranch113453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113468 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338941774) (Tr.node (17179869184, 29613860974) (Tr.node
    (17179869184, 29450416939) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514540891) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001366147) (Tr.node
    (17179869184, 29484280853) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552093783) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414962511) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32964334182)`. -/
def tailBranch113469 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32964334182) (Tr.node (17179869184, 30940282677) (Tr.node (17179869184,
    30124655312) (Tr.node (17179869184, 29588488654) (Tr.node (17179869184, 29447509307) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502644878) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781136903) (Tr.node (17179869184, 29457896661) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734916) .nil .nil) .nil))) tailBranch113468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113483 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338578984) (Tr.node (17179869184, 29613758126) (Tr.node
    (17179869184, 29450414563) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514511437) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001361198) (Tr.node
    (17179869184, 29484215911) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552089055) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414892492) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32949840297)`. -/
def tailBranch113484 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32949840297) (Tr.node (17179869184, 30939120941) (Tr.node (17179869184,
    30124424072) (Tr.node (17179869184, 29588387758) (Tr.node (17179869184, 29447468671) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502643753) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29781033190) (Tr.node (17179869184, 29457876533) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524734367) .nil .nil) .nil))) tailBranch113483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113498 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338358564) (Tr.node (17179869184, 29613677241) (Tr.node
    (17179869184, 29450413172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514481989) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001361101) (Tr.node
    (17179869184, 29484143541) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552087120) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414822481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32940568365)`. -/
def tailBranch113499 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32940568365) (Tr.node (17179869184, 30938435519) (Tr.node (17179869184,
    30124103813) (Tr.node (17179869184, 29588286886) (Tr.node (17179869184, 29447423750) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502643447) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780897898) (Tr.node (17179869184, 29457852645) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524732385) .nil .nil) .nil))) tailBranch113498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113513 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338245105) (Tr.node (17179869184, 29613615675) (Tr.node
    (17179869184, 29450412503) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514445942) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001356159) (Tr.node
    (17179869184, 29484078617) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552085186) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414747378) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32926148803)`. -/
def tailBranch113514 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32926148803) (Tr.node (17179869184, 30937276704) (Tr.node (17179869184,
    30123872763) (Tr.node (17179869184, 29588166372) (Tr.node (17179869184, 29447383123) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502642322) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780794244) (Tr.node (17179869184, 29457832522) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524730402) .nil .nil) .nil))) tailBranch113513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113528 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338131722) (Tr.node (17179869184, 29613554125) (Tr.node
    (17179869184, 29450411834) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514409902) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001351219) (Tr.node
    (17179869184, 29484013702) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552083251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414672284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32911760019)`. -/
def tailBranch113529 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32911760019) (Tr.node (17179869184, 30936119070) (Tr.node (17179869184,
    30123641829) (Tr.node (17179869184, 29588045887) (Tr.node (17179869184, 29447342502) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502641198) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780690624) (Tr.node (17179869184, 29457812402) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524728420) .nil .nil) .nil))) tailBranch113528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113543 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338089950) (Tr.node (17179869184, 29613509245) (Tr.node
    (17179869184, 29450410443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514373868) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001334141) (Tr.node
    (17179869184, 29483955825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552078530) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414591921) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32902527804)`. -/
def tailBranch113544 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32902527804) (Tr.node (17179869184, 30934962616) (Tr.node (17179869184,
    30123322145) (Tr.node (17179869184, 29587904035) (Tr.node (17179869184, 29447297598) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502638744) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780614401) (Tr.node (17179869184, 29457792284) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524724116) .nil .nil) .nil))) tailBranch113543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113558 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338048207) (Tr.node (17179869184, 29613447735) (Tr.node
    (17179869184, 29450408070) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514330578) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001297647) (Tr.node
    (17179869184, 29483904579) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552069802) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414516844) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32888212262)`. -/
def tailBranch113559 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32888212262) (Tr.node (17179869184, 30933213076) (Tr.node (17179869184,
    30123091400) (Tr.node (17179869184, 29587783605) (Tr.node (17179869184, 29447252700) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502636291) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780561363) (Tr.node (17179869184, 29457768411) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524722134) .nil .nil) .nil))) tailBranch113558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113573 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338042982) (Tr.node (17179869184, 29613366994) (Tr.node
    (17179869184, 29450406680) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514294556) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001234477) (Tr.node
    (17179869184, 29483853340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552055845) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414446870) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32879009580)`. -/
def tailBranch113574 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32879009580) (Tr.node (17179869184, 30932058432) (Tr.node (17179869184,
    30122860770) (Tr.node (17179869184, 29587682835) (Tr.node (17179869184, 29447203306) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502635167) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780527306) (Tr.node (17179869184, 29457740463) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524721585) .nil .nil) .nil))) tailBranch113573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113588 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30338037761) (Tr.node (17179869184, 29613286275) (Tr.node
    (17179869184, 29450405290) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514258541) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001171332) (Tr.node
    (17179869184, 29483802110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552041892) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414376905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32869826376)`. -/
def tailBranch113589 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32869826376) (Tr.node (17179869184, 30930904961) (Tr.node (17179869184,
    30122630255) (Tr.node (17179869184, 29587582090) (Tr.node (17179869184, 29447153919) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502634043) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780493261) (Tr.node (17179869184, 29457712519) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524721036) .nil .nil) .nil))) tailBranch113588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113603 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337996173) (Tr.node (17179869184, 29613183738) (Tr.node
    (17179869184, 29450403900) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514229121) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001134863) (Tr.node
    (17179869184, 29483757102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552033167) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414301855) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32864600940)`. -/
def tailBranch113604 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32864600940) (Tr.node (17179869184, 30929162073) (Tr.node (17179869184,
    30122399855) (Tr.node (17179869184, 29587461759) (Tr.node (17179869184, 29447099824) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502633736) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780459226) (Tr.node (17179869184, 29457680180) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524719056) .nil .nil) .nil))) tailBranch113603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113618 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337990946) (Tr.node (17179869184, 29613081230) (Tr.node
    (17179869184, 29450401528) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514193119) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001117781) (Tr.node
    (17179869184, 29483705888) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552019221) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414231905) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32855465888)`. -/
def tailBranch113619 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32855465888) (Tr.node (17179869184, 30928010403) (Tr.node (17179869184,
    30122081156) (Tr.node (17179869184, 29587361058) (Tr.node (17179869184, 29447045736) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502632613) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780406279) (Tr.node (17179869184, 29457652243) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524717077) .nil .nil) .nil))) tailBranch113618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113633 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337987445) (Tr.node (17179869184, 29613000568) (Tr.node
    (17179869184, 29450400138) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514163709) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001100706) (Tr.node
    (17179869184, 29483648069) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552010498) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414161963) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32846350048)`. -/
def tailBranch113634 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32846350048) (Tr.node (17179869184, 30927327082) (Tr.node (17179869184,
    30121850944) (Tr.node (17179869184, 29587260383) (Tr.node (17179869184, 29446996366) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502632306) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780372261) (Tr.node (17179869184, 29457628384) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524712782) .nil .nil) .nil))) tailBranch113633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113648 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337983948) (Tr.node (17179869184, 29612919929) (Tr.node
    (17179869184, 29450398748) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514134304) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001083638) (Tr.node
    (17179869184, 29483590259) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29552001778) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414092030) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32837253338)`. -/
def tailBranch113649 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32837253338) (Tr.node (17179869184, 30926644452) (Tr.node (17179869184,
    30121620847) (Tr.node (17179869184, 29587159732) (Tr.node (17179869184, 29446947001) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631999) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780338255) (Tr.node (17179869184, 29457604529) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524708488) .nil .nil) .nil))) tailBranch113648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113663 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337978756) (Tr.node (17179869184, 29612839312) (Tr.node
    (17179869184, 29450398080) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514098324) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001066576) (Tr.node
    (17179869184, 29483539066) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551997058) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29414027013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32828175679)`. -/
def tailBranch113664 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32828175679) (Tr.node (17179869184, 30925497339) (Tr.node (17179869184,
    30121464742) (Tr.node (17179869184, 29587076940) (Tr.node (17179869184, 29446892934) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631996) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780285374) (Tr.node (17179869184, 29457584428) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524704194) .nil .nil) .nil))) tailBranch113663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113678 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337937520) (Tr.node (17179869184, 29612758718) (Tr.node
    (17179869184, 29450396691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514062351) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001061605) (Tr.node
    (17179869184, 29483494086) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551995119) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413962005) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32822976804)`. -/
def tailBranch113679 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32822976804) (Tr.node (17179869184, 30924351384) (Tr.node (17179869184,
    30121368268) (Tr.node (17179869184, 29586976343) (Tr.node (17179869184, 29446833952) .nil
    .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29502631788) .nil .nil) .nil)) (Tr.node (1,
    0) (Tr.node (17179869184, 29780232510) (Tr.node (17179869184, 29457567759) .nil .nil) .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29524702215) .nil .nil) .nil))) tailBranch113678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch113693 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) (Tr.node (17179869184, 30337896311) (Tr.node (17179869184, 29612656380) (Tr.node
    (17179869184, 29450394321) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29514019146) .nil .nil) .nil)) (Tr.node (1, 0) (Tr.node (17179869184, 30001056636) (Tr.node
    (17179869184, 29483454917) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184,
    29551993180) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29413901732) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
