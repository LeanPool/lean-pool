/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie035
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie036
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie037
public import LeanPool.TernaryGoldbach.MinorArcs.G2TailReplay.Trie038
public import LeanPool.TernaryGoldbach.MinorArcs.T2Kernel

/-! # Shared branches of the rounded tail weights -/

@[expose] public section

namespace TernaryGoldbach.MinorArcs.G2TailNum

open TernaryGoldbach.MinorArcs.T2K (Tr)

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32650042432)`. -/
def tailBranch129953 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32650042432) (Tr.node (17179869184, 30333829860) (Tr.node (17179869184,
    29610096209) (Tr.node (17179869184, 29450266754) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508883519) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399746034) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998664477) (Tr.node (17179869184,
    29481831110) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551935347) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411232824) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129954 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129953 tailBranch122273

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129955 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126114 tailBranch129954

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32647427143)`. -/
def tailBranch129968 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32647427143) (Tr.node (17179869184, 30333827507) (Tr.node (17179869184,
    29610076758) (Tr.node (17179869184, 29450262593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508824251) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399689582) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998535237) (Tr.node (17179869184,
    29481802622) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551932470) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411197366) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129969 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129968 tailBranch122288

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129970 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126129 tailBranch129969

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32646407725)`. -/
def tailBranch129983 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32646407725) (Tr.node (17179869184, 30333821925) (Tr.node (17179869184,
    29610065876) (Tr.node (17179869184, 29450259760) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508764993) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399636835) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998361064) (Tr.node (17179869184,
    29481769232) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931602) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411165345) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129984 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129983 tailBranch122303

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129985 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126144 tailBranch129984

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32643805683)`. -/
def tailBranch129998 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32643805683) (Tr.node (17179869184, 30333816347) (Tr.node (17179869184,
    29610061089) (Tr.node (17179869184, 29450258000) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508714142) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399587666) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29998135310) (Tr.node (17179869184,
    29481740753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931574) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411136585) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch129999 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch129998 tailBranch122318

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130000 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126159 tailBranch129999

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32638902624)`. -/
def tailBranch130013 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32638902624) (Tr.node (17179869184, 30333814013) (Tr.node (17179869184,
    29610059927) (Tr.node (17179869184, 29450257059) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508654906) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399541949) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997961254) (Tr.node (17179869184,
    29481712277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551931219) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411104572) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130014 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130013 tailBranch122333

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130015 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126174 tailBranch130014

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32634008570)`. -/
def tailBranch130028 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32634008570) (Tr.node (17179869184, 30333811680) (Tr.node (17179869184,
    29610058766) (Tr.node (17179869184, 29450256117) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508595681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399496236) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997787264) (Tr.node (17179869184,
    29481683806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930864) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411072563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130029 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130028 tailBranch122348

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130030 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126189 tailBranch130029

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32626114751)`. -/
def tailBranch130043 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32626114751) (Tr.node (17179869184, 30333806136) (Tr.node (17179869184,
    29610058765) (Tr.node (17179869184, 29450255176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508544855) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399453849) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997658193) (Tr.node (17179869184,
    29481650438) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930836) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411043812) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130044 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130043 tailBranch122363

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130045 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126204 tailBranch130044

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32614522438)`. -/
def tailBranch130058 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32614522438) (Tr.node (17179869184, 30333803814) (Tr.node (17179869184,
    29610058764) (Tr.node (17179869184, 29450254799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508485652) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399408146) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997484356) (Tr.node (17179869184,
    29481621975) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551930482) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29411018145) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130059 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130058 tailBranch122378

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130060 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126219 tailBranch130059

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32606651331)`. -/
def tailBranch130073 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32606651331) (Tr.node (17179869184, 30333774683) (Tr.node (17179869184,
    29610057466) (Tr.node (17179869184, 29450254732) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508417439) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399365766) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997355368) (Tr.node (17179869184,
    29481588618) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551928639) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410992481) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130074 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130073 tailBranch122393

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130075 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126234 tailBranch130074

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32598794574)`. -/
def tailBranch130088 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32598794574) (Tr.node (17179869184, 30333745571) (Tr.node (17179869184,
    29610056167) (Tr.node (17179869184, 29450254666) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508349237) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399323391) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997226430) (Tr.node (17179869184,
    29481555267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926796) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410966820) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130089 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130088 tailBranch122408

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130090 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126249 tailBranch130089

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32590952115)`. -/
def tailBranch130103 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32590952115) (Tr.node (17179869184, 30333716477) (Tr.node (17179869184,
    29610051120) (Tr.node (17179869184, 29450254289) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508290063) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399281020) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997097542) (Tr.node (17179869184,
    29481516637) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551926442) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410944065) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130104 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130103 tailBranch122423

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130105 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126264 tailBranch130104

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32583123902)`. -/
def tailBranch130118 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32583123902) (Tr.node (17179869184, 30333714139) (Tr.node (17179869184,
    29610049822) (Tr.node (17179869184, 29450253349) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508230899) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399235337) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29997006741) (Tr.node (17179869184,
    29481483295) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924600) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410918410) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130119 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130118 tailBranch122438

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130120 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126279 tailBranch130119

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32571665895)`. -/
def tailBranch130133 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32571665895) (Tr.node (17179869184, 30333711802) (Tr.node (17179869184,
    29610044779) (Tr.node (17179869184, 29450251593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508162737) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399186218) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29996877967) (Tr.node (17179869184,
    29481444678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551924246) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410889681) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130134 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130133 tailBranch122453

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130135 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126294 tailBranch130134

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32560228626)`. -/
def tailBranch130148 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32560228626) (Tr.node (17179869184, 30333709466) (Tr.node (17179869184,
    29610039738) (Tr.node (17179869184, 29450249837) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508094587) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399137103) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29996749244) (Tr.node (17179869184,
    29481406067) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551923891) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410860956) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130149 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130148 tailBranch122468

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130150 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126309 tailBranch130149

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32544505313)`. -/
def tailBranch130163 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32544505313) (Tr.node (17179869184, 30333704065) (Tr.node (17179869184,
    29610034698) (Tr.node (17179869184, 29450248897) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29508035451) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399084430) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29996620569) (Tr.node (17179869184,
    29481372738) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551922052) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410828985) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130164 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130163 tailBranch122483

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130165 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126324 tailBranch130164

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32523834505)`. -/
def tailBranch130178 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32523834505) (Tr.node (17179869184, 30333701740) (Tr.node (17179869184,
    29610029660) (Tr.node (17179869184, 29450247957) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507967327) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29399028073) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29996447414) (Tr.node (17179869184,
    29481334139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551920213) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410793595) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130179 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130178 tailBranch122498

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130180 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126339 tailBranch130179

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32508159466)`. -/
def tailBranch130193 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32508159466) (Tr.node (17179869184, 30333672914) (Tr.node (17179869184,
    29610024622) (Tr.node (17179869184, 29450246202) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507899214) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398975409) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29996223229) (Tr.node (17179869184,
    29481300819) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551915733) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410761630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130194 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130193 tailBranch122513

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130195 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126354 tailBranch130194

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32492512595)`. -/
def tailBranch130208 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32492512595) (Tr.node (17179869184, 30333644106) (Tr.node (17179869184,
    29610019587) (Tr.node (17179869184, 29450244447) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507831114) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398922751) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29995999129) (Tr.node (17179869184,
    29481267504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551911254) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410729670) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130209 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130208 tailBranch122528

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130210 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126369 tailBranch130209

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32481142545)`. -/
def tailBranch130223 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32481142545) (Tr.node (17179869184, 30333559414) (Tr.node (17179869184,
    29610018287) (Tr.node (17179869184, 29450242692) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507753399) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398873660) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29995717511) (Tr.node (17179869184,
    29481228924) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551906776) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410694293) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130224 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130223 tailBranch122543

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130225 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126384 tailBranch130224

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32469792853)`. -/
def tailBranch130238 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32469792853) (Tr.node (17179869184, 30333389540) (Tr.node (17179869184,
    29610016987) (Tr.node (17179869184, 29450241753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507685321) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398824574) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29995371862) (Tr.node (17179869184,
    29481184695) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551898506) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410658920) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130239 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130238 tailBranch122558

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130240 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126399 tailBranch130239

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32454246221)`. -/
def tailBranch130253 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32454246221) (Tr.node (17179869184, 30333105298) (Tr.node (17179869184,
    29610011958) (Tr.node (17179869184, 29450239998) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507617255) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398775493) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29995090436) (Tr.node (17179869184,
    29481134432) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551890238) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410619959) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130254 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130253 tailBranch122573

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130255 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126414 tailBranch130254

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32438727327)`. -/
def tailBranch130268 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32438727327) (Tr.node (17179869184, 30332821236) (Tr.node (17179869184,
    29610006931) (Tr.node (17179869184, 29450238245) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507549201) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398726417) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29994809118) (Tr.node (17179869184,
    29481084176) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551881971) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410581002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130269 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130268 tailBranch122588

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130270 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126429 tailBranch130269

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32427424472)`. -/
def tailBranch130283 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32427424472) (Tr.node (17179869184, 30332651557) (Tr.node (17179869184,
    29609995751) (Tr.node (17179869184, 29450237305) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507490136) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398680781) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29994585344) (Tr.node (17179869184,
    29481033928) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551868766) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410545640) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130284 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130283 tailBranch122603

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130285 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126444 tailBranch130284

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32411968779)`. -/
def tailBranch130298 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32411968779) (Tr.node (17179869184, 30332367934) (Tr.node (17179869184,
    29609975999) (Tr.node (17179869184, 29450235552) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507439422) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398638457) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29994361656) (Tr.node (17179869184,
    29480977267) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551849472) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410513699) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130299 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130298 tailBranch122618

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130300 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126459 tailBranch130299

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32400699222)`. -/
def tailBranch130313 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32400699222) (Tr.node (17179869184, 30332084490) (Tr.node (17179869184,
    29609964823) (Tr.node (17179869184, 29450233799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507396419) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398592830) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29994080708) (Tr.node (17179869184,
    29480927033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551836271) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410485003) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130314 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130313 tailBranch122633

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130315 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126474 tailBranch130314

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32389449628)`. -/
def tailBranch130328 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32389449628) (Tr.node (17179869184, 30331801223) (Tr.node (17179869184,
    29609953651) (Tr.node (17179869184, 29450232046) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507353424) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398547207) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29993799867) (Tr.node (17179869184,
    29480876806) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551823073) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410456311) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130329 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130328 tailBranch122648

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130330 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126489 tailBranch130329

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32374091743)`. -/
def tailBranch130343 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32374091743) (Tr.node (17179869184, 30331631785) (Tr.node (17179869184,
    29609933920) (Tr.node (17179869184, 29450229228) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507317500) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398498158) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29993576394) (Tr.node (17179869184,
    29480820172) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551814811) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410427622) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130344 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130343 tailBranch122663

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130345 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126504 tailBranch130344

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32354005313)`. -/
def tailBranch130358 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32354005313) (Tr.node (17179869184, 30331546997) (Tr.node (17179869184,
    29609903220) (Tr.node (17179869184, 29450225094) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507274521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398445559) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29993295792) (Tr.node (17179869184,
    29480769960) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551806551) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410402002) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130359 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130358 tailBranch122678

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130360 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126519 tailBranch130359

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32333954277)`. -/
def tailBranch130373 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32333954277) (Tr.node (17179869184, 30331517794) (Tr.node (17179869184,
    29609883498) (Tr.node (17179869184, 29450222277) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507231550) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398392966) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29992951614) (Tr.node (17179869184,
    29480725781) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551793363) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410373320) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130374 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130373 tailBranch122693

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130375 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126534 tailBranch130374

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32313938511)`. -/
def tailBranch130388 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32313938511) (Tr.node (17179869184, 30331488609) (Tr.node (17179869184,
    29609863781) (Tr.node (17179869184, 29450219460) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507188586) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398340377) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29992607568) (Tr.node (17179869184,
    29480681609) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551780179) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410344641) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130389 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130388 tailBranch122708

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130390 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126549 tailBranch130389

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32298665227)`. -/
def tailBranch130403 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32298665227) (Tr.node (17179869184, 30331459443) (Tr.node (17179869184,
    29609852613) (Tr.node (17179869184, 29450217707) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507152684) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398284118) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29992327241) (Tr.node (17179869184,
    29480637443) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551760926) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410319029) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130404 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130403 tailBranch122723

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130405 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126564 tailBranch130404

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32278728426)`. -/
def tailBranch130418 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32278728426) (Tr.node (17179869184, 30331456856) (Tr.node (17179869184,
    29609832910) (Tr.node (17179869184, 29450214891) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507123207) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398231540) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29991983484) (Tr.node (17179869184,
    29480593284) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551747746) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410296312) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130419 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130418 tailBranch122738

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130420 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126579 tailBranch130419

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32263500940)`. -/
def tailBranch130433 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32263500940) (Tr.node (17179869184, 30331427752) (Tr.node (17179869184,
    29609802269) (Tr.node (17179869184, 29450213139) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507099521) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398175292) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29991639857) (Tr.node (17179869184,
    29480543113) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551739489) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410276313) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130434 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130433 tailBranch122753

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130435 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126594 tailBranch130434

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32248300052)`. -/
def tailBranch130448 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32248300052) (Tr.node (17179869184, 30331398666) (Tr.node (17179869184,
    29609771636) (Tr.node (17179869184, 29450211387) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507075839) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398119050) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29991296362) (Tr.node (17179869184,
    29480492949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551731235) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410256317) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130449 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130448 tailBranch122768

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130450 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126609 tailBranch130449

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32228484883)`. -/
def tailBranch130463 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32228484883) (Tr.node (17179869184, 30331314555) (Tr.node (17179869184,
    29609741012) (Tr.node (17179869184, 29450208573) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507057312) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398059015) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29991016394) (Tr.node (17179869184,
    29480448808) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551718066) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410233608) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130464 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130463 tailBranch122783

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130465 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126624 tailBranch130464

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32213329380)`. -/
def tailBranch130478 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32213329380) (Tr.node (17179869184, 30331146993) (Tr.node (17179869184,
    29609721322) (Tr.node (17179869184, 29450205758) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507033640) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29398002784) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29990673186) (Tr.node (17179869184,
    29480410303) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551698842) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410210901) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130479 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130478 tailBranch122798

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130480 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126639 tailBranch130479

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32198200211)`. -/
def tailBranch130493 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32198200211) (Tr.node (17179869184, 30330867663) (Tr.node (17179869184,
    29609710157) (Tr.node (17179869184, 29450201631) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29507015118) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397942762) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29990260361) (Tr.node (17179869184,
    29480366175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551679622) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410185309) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130494 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130493 tailBranch122813

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130495 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126654 tailBranch130494

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32183097286)`. -/
def tailBranch130508 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32183097286) (Tr.node (17179869184, 30330588507) (Tr.node (17179869184,
    29609698995) (Tr.node (17179869184, 29450197504) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506996600) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397882747) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29989847692) (Tr.node (17179869184,
    29480322055) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551660407) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410159721) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130509 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130508 tailBranch122828

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130510 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126669 tailBranch130509

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32171990666)`. -/
def tailBranch130523 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32171990666) (Tr.node (17179869184, 30330169553) (Tr.node (17179869184,
    29609693951) (Tr.node (17179869184, 29450194691) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506978084) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397826532) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29989435181) (Tr.node (17179869184,
    29480271933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551634004) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410137021) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130524 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130523 tailBranch122843

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130525 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126684 tailBranch130524

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32160903245)`. -/
def tailBranch130538 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32160903245) (Tr.node (17179869184, 30329750861) (Tr.node (17179869184,
    29609688908) (Tr.node (17179869184, 29450190565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506954431) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397766529) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29989092420) (Tr.node (17179869184,
    29480227825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551614795) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410117036) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130539 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130538 tailBranch122858

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130540 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126699 tailBranch130539

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32145893210)`. -/
def tailBranch130553 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32145893210) (Tr.node (17179869184, 30329472071) (Tr.node (17179869184,
    29609687581) (Tr.node (17179869184, 29450187753) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506925014) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397702615) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29988680251) (Tr.node (17179869184,
    29480183723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551595591) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410097054) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130554 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130553 tailBranch122873

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130555 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126714 tailBranch130554

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32130909033)`. -/
def tailBranch130568 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32130909033) (Tr.node (17179869184, 30329193454) (Tr.node (17179869184,
    29609686255) (Tr.node (17179869184, 29450184940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506895602) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397638707) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29988268238) (Tr.node (17179869184,
    29480139628) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551576390) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410077074) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130569 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130568 tailBranch122888

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130570 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126729 tailBranch130569

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32111441859)`. -/
def tailBranch130583 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32111441859) (Tr.node (17179869184, 30328775736) (Tr.node (17179869184,
    29609686251) (Tr.node (17179869184, 29450182128) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506871959) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397578721) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29987780541) (Tr.node (17179869184,
    29480095539) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551563234) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410054386) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130584 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130583 tailBranch122903

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130585 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126744 tailBranch130584

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32096501904)`. -/
def tailBranch130598 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32096501904) (Tr.node (17179869184, 30328191071) (Tr.node (17179869184,
    29609686248) (Tr.node (17179869184, 29450179316) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506842559) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397522533) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29987368815) (Tr.node (17179869184,
    29480057073) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551554981) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410034410) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130599 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130598 tailBranch122918

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130600 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126759 tailBranch130599

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32077109655)`. -/
def tailBranch130613 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32077109655) (Tr.node (17179869184, 30327411721) (Tr.node (17179869184,
    29609684924) (Tr.node (17179869184, 29450177565) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506806775) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397470017) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29986881518) (Tr.node (17179869184,
    29480018613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551541832) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29410014437) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130614 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130613 tailBranch122933

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130615 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126774 tailBranch130614

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32057750584)`. -/
def tailBranch130628 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32057750584) (Tr.node (17179869184, 30326632854) (Tr.node (17179869184,
    29609683600) (Tr.node (17179869184, 29450175814) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506770998) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397417507) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29986394407) (Tr.node (17179869184,
    29479980159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551528686) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409994466) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130629 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130628 tailBranch122948

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130630 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126789 tailBranch130629

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32038424577)`. -/
def tailBranch130643 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32038424577) (Tr.node (17179869184, 30325631950) (Tr.node (17179869184,
    29609678578) (Tr.node (17179869184, 29450173004) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506741610) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397365002) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29985983094) (Tr.node (17179869184,
    29479946940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551520437) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409971788) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130644 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130643 tailBranch122963

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130645 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126804 tailBranch130644

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 32014119823)`. -/
def tailBranch130658 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 32014119823) (Tr.node (17179869184, 30324853922) (Tr.node (17179869184,
    29609667480) (Tr.node (17179869184, 29450171254) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506712228) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397312502) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29985641123) (Tr.node (17179869184,
    29479908498) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551515947) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409951822) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130659 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130658 tailBranch122978

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130660 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126819 tailBranch130659

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31994851574)`. -/
def tailBranch130673 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31994851574) (Tr.node (17179869184, 30324076376) (Tr.node (17179869184,
    29609647937) (Tr.node (17179869184, 29450170313) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506676472) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397256344) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29985362051) (Tr.node (17179869184,
    29479875287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551507703) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409934392) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130674 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130673 tailBranch122993

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130675 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126834 tailBranch130674

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31975616067)`. -/
def tailBranch130688 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31975616067) (Tr.node (17179869184, 30323299312) (Tr.node (17179869184,
    29609628399) (Tr.node (17179869184, 29450169373) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506640722) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397200192) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29985083085) (Tr.node (17179869184,
    29479842082) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551499460) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409916964) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130689 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130688 tailBranch123008

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130690 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126849 tailBranch130689

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31951452875)`. -/
def tailBranch130703 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31951452875) (Tr.node (17179869184, 30322301328) (Tr.node (17179869184,
    29609617306) (Tr.node (17179869184, 29450167624) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506611353) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397140259) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29984804225) (Tr.node (17179869184,
    29479803659) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551494972) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409897005) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130704 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130703 tailBranch123023

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130705 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126864 tailBranch130704

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31932274605)`. -/
def tailBranch130718 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31932274605) (Tr.node (17179869184, 30321055145) (Tr.node (17179869184,
    29609612282) (Tr.node (17179869184, 29450165875) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506587736) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397084118) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29984462847) (Tr.node (17179869184,
    29479770462) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551493106) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409874342) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130719 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130718 tailBranch123038

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130720 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126879 tailBranch130719

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31908201944)`. -/
def tailBranch130733 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31908201944) (Tr.node (17179869184, 30319533588) (Tr.node (17179869184,
    29609607260) (Tr.node (17179869184, 29450163068) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506569244) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29397024198) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29984184176) (Tr.node (17179869184,
    29479732051) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492729) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409854387) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130734 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130733 tailBranch123053

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130735 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126894 tailBranch130734

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31884169911)`. -/
def tailBranch130748 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31884169911) (Tr.node (17179869184, 30318012972) (Tr.node (17179869184,
    29609602239) (Tr.node (17179869184, 29450160261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506550755) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396964285) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29983905610) (Tr.node (17179869184,
    29479693646) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551492351) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409834434) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130749 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130748 tailBranch123068

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130750 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126909 tailBranch130749

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31865072966)`. -/
def tailBranch130763 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31865072966) (Tr.node (17179869184, 30316493296) (Tr.node (17179869184,
    29609600909) (Tr.node (17179869184, 29450156147) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506527152) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396908160) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29983564670) (Tr.node (17179869184,
    29479649649) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491974) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409817015) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130764 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130763 tailBranch123083

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130765 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126924 tailBranch130764

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31846008144)`. -/
def tailBranch130778 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31846008144) (Tr.node (17179869184, 30315249707) (Tr.node (17179869184,
    29609600905) (Tr.node (17179869184, 29450153341) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506497815) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396852041) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29983155113) (Tr.node (17179869184,
    29479599682) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491956) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409801957) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130779 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130778 tailBranch123098

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130780 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126939 tailBranch130779

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31831283967)`. -/
def tailBranch130793 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31831283967) (Tr.node (17179869184, 30313732086) (Tr.node (17179869184,
    29609599864) (Tr.node (17179869184, 29450151593) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506468484) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396792147) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29982670712) (Tr.node (17179869184,
    29479555697) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491579) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409789089) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130794 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130793 tailBranch123113

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130795 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126954 tailBranch130794

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31816584474)`. -/
def tailBranch130808 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31816584474) (Tr.node (17179869184, 30312215402) (Tr.node (17179869184,
    29609598823) (Tr.node (17179869184, 29450149844) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506439157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396732258) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29982186494) (Tr.node (17179869184,
    29479511718) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551491202) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409776221) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130809 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130808 tailBranch123128

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130810 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126969 tailBranch130809

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31797630679)`. -/
def tailBranch130823 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31797630679) (Tr.node (17179869184, 30310398190) (Tr.node (17179869184,
    29609594390) (Tr.node (17179869184, 29450148904) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506415568) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396676156) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29981702458) (Tr.node (17179869184,
    29479467746) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490826) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409765370) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130824 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130823 tailBranch123143

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130825 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126984 tailBranch130824

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31782973620)`. -/
def tailBranch130838 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31782973620) (Tr.node (17179869184, 30308883198) (Tr.node (17179869184,
    29609593350) (Tr.node (17179869184, 29450147156) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506397092) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396616280) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29981218606) (Tr.node (17179869184,
    29479429370) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490807) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409752506) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130839 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130838 tailBranch123158

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130840 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch126999 tailBranch130839

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31772050188)`. -/
def tailBranch130853 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31772050188) (Tr.node (17179869184, 30307642637) (Tr.node (17179869184,
    29609593345) (Tr.node (17179869184, 29450145408) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506383102) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396552509) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29980809714) (Tr.node (17179869184,
    29479396208) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490431) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409737458) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130854 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130853 tailBranch123173

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130855 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127014 tailBranch130854

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31761144947)`. -/
def tailBranch130868 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31761144947) (Tr.node (17179869184, 30306402839) (Tr.node (17179869184,
    29609593341) (Tr.node (17179869184, 29450143661) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506369115) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396488745) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29980400977) (Tr.node (17179869184,
    29479363050) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551490055) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409722412) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130869 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130868 tailBranch123188

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130870 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127029 tailBranch130869

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31753405657)`. -/
def tailBranch130883 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31753405657) (Tr.node (17179869184, 30305163805) (Tr.node (17179869184,
    29609592022) (Tr.node (17179869184, 29450142721) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506350650) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396420965) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29979917731) (Tr.node (17179869184,
    29479324693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551488198) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409707367) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130884 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130883 tailBranch123203

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130885 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127044 tailBranch130884

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31748282981)`. -/
def tailBranch130898 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31748282981) (Tr.node (17179869184, 30303653067) (Tr.node (17179869184,
    29609587043) (Tr.node (17179869184, 29450140974) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506327087) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396357213) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29979434668) (Tr.node (17179869184,
    29479291545) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551486342) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409689970) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130899 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130898 tailBranch123218

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130900 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127059 tailBranch130899

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31743168793)`. -/
def tailBranch130913 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31743168793) (Tr.node (17179869184, 30301844097) (Tr.node (17179869184,
    29609582064) (Tr.node (17179869184, 29450140035) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506297809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396293468) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29978870988) (Tr.node (17179869184,
    29479253200) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485966) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409670048) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130914 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130913 tailBranch123233

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130915 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127074 tailBranch130914

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31738063066)`. -/
def tailBranch130928 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31738063066) (Tr.node (17179869184, 30300036239) (Tr.node (17179869184,
    29609577087) (Tr.node (17179869184, 29450139095) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506268536) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396229729) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29978307520) (Tr.node (17179869184,
    29479214860) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485590) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409650129) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130929 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130928 tailBranch123248

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130930 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127089 tailBranch130929

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31732965770)`. -/
def tailBranch130943 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31732965770) (Tr.node (17179869184, 30298229489) (Tr.node (17179869184,
    29609566114) (Tr.node (17179869184, 29450138714) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506239268) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396161978) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29977657351) (Tr.node (17179869184,
    29479181725) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551485571) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409627518) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130944 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130943 tailBranch123263

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130945 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127104 tailBranch130944

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31729921989)`. -/
def tailBranch130958 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31729921989) (Tr.node (17179869184, 30296098890) (Tr.node (17179869184,
    29609546809) (Tr.node (17179869184, 29450138333) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506215720) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396090092) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29976914352) (Tr.node (17179869184,
    29479148595) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484791) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409607603) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130959 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130958 tailBranch123278

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130960 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127119 tailBranch130959

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31728401067)`. -/
def tailBranch130973 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31728401067) (Tr.node (17179869184, 30294294165) (Tr.node (17179869184,
    29609535840) (Tr.node (17179869184, 29450137952) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506197267) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29396013950) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29976171634) (Tr.node (17179869184,
    29479120287) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484773) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409590214) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130974 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130973 tailBranch123293

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130975 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127134 tailBranch130974

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726882645)`. -/
def tailBranch130988 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726882645) (Tr.node (17179869184, 30292490545) (Tr.node (17179869184,
    29609524873) (Tr.node (17179869184, 29450137571) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506178818) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395937816) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29975429194) (Tr.node (17179869184,
    29479091983) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551484754) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409572826) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130989 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch130988 tailBranch123308

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch130990 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127149 tailBranch130989

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726358774)`. -/
def tailBranch131003 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726358774) (Tr.node (17179869184, 30290985061) (Tr.node (17179869184,
    29609513910) (Tr.node (17179869184, 29450136632) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506155283) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395861690) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29974779903) (Tr.node (17179869184,
    29479068120) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483975) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409552919) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131004 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131003 tailBranch123323

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131005 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127164 tailBranch131004

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31726311684)`. -/
def tailBranch131018 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31726311684) (Tr.node (17179869184, 30289183838) (Tr.node (17179869184,
    29609494634) (Tr.node (17179869184, 29450136252) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506126047) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395785572) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29974217455) (Tr.node (17179869184,
    29479039825) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483957) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409533014) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131019 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131018 tailBranch123338

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131020 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127179 tailBranch131019

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725790721)`. -/
def tailBranch131033 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725790721) (Tr.node (17179869184, 30287060783) (Tr.node (17179869184,
    29609483675) (Tr.node (17179869184, 29450136181) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506090494) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395713721) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29973735560) (Tr.node (17179869184,
    29479006723) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483938) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409515632) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131034 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131033 tailBranch123353

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131035 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127194 tailBranch131034

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725270609)`. -/
def tailBranch131048 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725270609) (Tr.node (17179869184, 30284939026) (Tr.node (17179869184,
    29609472718) (Tr.node (17179869184, 29450136111) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506054947) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395641877) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29973253847) (Tr.node (17179869184,
    29478973626) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483920) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409498252) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131049 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131048 tailBranch123368

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131050 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127209 tailBranch131049

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31725223034)`. -/
def tailBranch131063 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31725223034) (Tr.node (17179869184, 30282469874) (Tr.node (17179869184,
    29609453463) (Tr.node (17179869184, 29450136103) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29506019407) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395565783) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29972692096) (Tr.node (17179869184,
    29478945343) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551483142) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409483224) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131064 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131063 tailBranch123383

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131065 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127224 tailBranch131064

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724705792)`. -/
def tailBranch131078 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724705792) (Tr.node (17179869184, 30280002230) (Tr.node (17179869184,
    29609423592) (Tr.node (17179869184, 29450136033) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505990188) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395485316) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29972130556) (Tr.node (17179869184,
    29478912256) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551480491) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409465848) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131079 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131078 tailBranch123398

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131080 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127239 tailBranch131079

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724658016)`. -/
def tailBranch131093 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724658016) (Tr.node (17179869184, 30277883946) (Tr.node (17179869184,
    29609404344) (Tr.node (17179869184, 29450136026) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505966670) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395400357) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29971649327) (Tr.node (17179869184,
    29478879175) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551474854) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409450823) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131094 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131093 tailBranch123413

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131095 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127254 tailBranch131094

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724610319)`. -/
def tailBranch131108 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724610319) (Tr.node (17179869184, 30275766953) (Tr.node (17179869184,
    29609385102) (Tr.node (17179869184, 29450136018) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505943157) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395315406) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29971168279) (Tr.node (17179869184,
    29478846098) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551469218) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409435799) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131109 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131108 tailBranch123428

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131110 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127269 tailBranch131109

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31724532263)`. -/
def tailBranch131123 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31724532263) (Tr.node (17179869184, 30273971907) (Tr.node (17179869184,
    29609355261) (Tr.node (17179869184, 29450136011) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505924723) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395225841) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29970761240) (Tr.node (17179869184,
    29478807846) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551459488) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409418430) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131124 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131123 tailBranch123443

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131125 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127284 tailBranch131124

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31723930770)`. -/
def tailBranch131138 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31723930770) (Tr.node (17179869184, 30272471924) (Tr.node (17179869184,
    29609325429) (Tr.node (17179869184, 29450135940) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505910750) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395140907) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29970421984) (Tr.node (17179869184,
    29478769601) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551444555) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409403409) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131139 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131138 tailBranch123458

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131140 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127299 tailBranch131139

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31722317537)`. -/
def tailBranch131153 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31722317537) (Tr.node (17179869184, 30271240218) (Tr.node (17179869184,
    29609282696) (Tr.node (17179869184, 29450135933) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505892324) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29395051361) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29970144297) (Tr.node (17179869184,
    29478725807) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551434828) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409388390) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131154 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131153 tailBranch123473

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131155 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127314 tailBranch131154

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31720706904)`. -/
def tailBranch131168 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31720706904) (Tr.node (17179869184, 30270009261) (Tr.node (17179869184,
    29609239975) (Tr.node (17179869184, 29450135926) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505873901) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394961825) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29969866714) (Tr.node (17179869184,
    29478682021) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551425103) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409373373) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131169 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131168 tailBranch123488

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131170 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127329 tailBranch131169

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31719098863)`. -/
def tailBranch131183 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31719098863) (Tr.node (17179869184, 30268512353) (Tr.node (17179869184,
    29609210160) (Tr.node (17179869184, 29450135855) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505859934) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394872297) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29969527887) (Tr.node (17179869184,
    29478643790) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551410182) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409356013) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131184 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131183 tailBranch123503

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131185 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127344 tailBranch131184

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718497546)`. -/
def tailBranch131198 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718497546) (Tr.node (17179869184, 30267282737) (Tr.node (17179869184,
    29609190931) (Tr.node (17179869184, 29450135848) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505845969) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394787396) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29969121769) (Tr.node (17179869184,
    29478600017) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551400460) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409336140) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131199 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131198 tailBranch123518

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131200 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127359 tailBranch131199

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718416670)`. -/
def tailBranch131213 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718416670) (Tr.node (17179869184, 30266053867) (Tr.node (17179869184,
    29609179972) (Tr.node (17179869184, 29450135841) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505835842) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394697887) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29968783172) (Tr.node (17179869184,
    29478561797) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551390741) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409318783) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131214 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131213 tailBranch123533

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131215 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127374 tailBranch131214

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718335924)`. -/
def tailBranch131228 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718335924) (Tr.node (17179869184, 30264825743) (Tr.node (17179869184,
    29609169017) (Tr.node (17179869184, 29450135833) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505825717) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394608388) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29968444701) (Tr.node (17179869184,
    29478523583) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551381023) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409301428) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131229 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131228 tailBranch123548

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131230 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127389 tailBranch131229

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718255307)`. -/
def tailBranch131243 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718255307) (Tr.node (17179869184, 30263837800) (Tr.node (17179869184,
    29609149809) (Tr.node (17179869184, 29450135763) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505818813) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394523512) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29968106357) (Tr.node (17179869184,
    29478490542) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551375391) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409281563) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131244 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131243 tailBranch123563

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131245 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127404 tailBranch131244

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718214012)`. -/
def tailBranch131258 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718214012) (Tr.node (17179869184, 30262850455) (Tr.node (17179869184,
    29609130606) (Tr.node (17179869184, 29450135693) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505811909) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394443136) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29967829266) (Tr.node (17179869184,
    29478452340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551372736) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409259017) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131259 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131258 tailBranch123578

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131260 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127419 tailBranch131259

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718134091)`. -/
def tailBranch131273 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718134091) (Tr.node (17179869184, 30262076688) (Tr.node (17179869184,
    29609111409) (Tr.node (17179869184, 29450135686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505801791) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394358277) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29967552279) (Tr.node (17179869184,
    29478408604) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371951) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409239156) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131274 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131273 tailBranch123593

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131275 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127434 tailBranch131274

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718054298)`. -/
def tailBranch131288 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718054298) (Tr.node (17179869184, 30261303390) (Tr.node (17179869184,
    29609092216) (Tr.node (17179869184, 29450135678) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505791674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394273427) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29967275395) (Tr.node (17179869184,
    29478364874) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551371166) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409219297) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131289 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131288 tailBranch123608

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131290 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127449 tailBranch131289

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31718013822)`. -/
def tailBranch131303 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31718013822) (Tr.node (17179869184, 30260318109) (Tr.node (17179869184,
    29609062494) (Tr.node (17179869184, 29450135608) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505784773) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394183976) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29967053534) (Tr.node (17179869184,
    29478326687) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370381) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409201951) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131304 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131303 tailBranch123623

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131305 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127464 tailBranch131304

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717973411)`. -/
def tailBranch131318 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717973411) (Tr.node (17179869184, 30259545625) (Tr.node (17179869184,
    29609019957) (Tr.node (17179869184, 29450135230) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505777873) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394094533) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966880573) (Tr.node (17179869184,
    29478282971) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551370360) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409186947) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131319 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131318 tailBranch123638

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131320 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127479 tailBranch131319

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717894856)`. -/
def tailBranch131333 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717894856) (Tr.node (17179869184, 30258959871) (Tr.node (17179869184,
    29608977430) (Tr.node (17179869184, 29450135160) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505770975) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29394009708) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966750402) (Tr.node (17179869184,
    29478239261) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551369576) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409174115) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131334 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131333 tailBranch123653

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131335 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127494 tailBranch131334

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717816426)`. -/
def tailBranch131348 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717816426) (Tr.node (17179869184, 30258374470) (Tr.node (17179869184,
    29608934916) (Tr.node (17179869184, 29450135090) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505764077) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393924892) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966620279) (Tr.node (17179869184,
    29478195558) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368792) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409161284) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131349 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131348 tailBranch123668

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131350 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127509 tailBranch131349

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717776812)`. -/
def tailBranch131363 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717776812) (Tr.node (17179869184, 30257603624) (Tr.node (17179869184,
    29608905216) (Tr.node (17179869184, 29450135083) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505753972) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393840084) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966447545) (Tr.node (17179869184,
    29478151861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551368772) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409148455) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131364 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131363 tailBranch123683

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131365 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127524 tailBranch131364

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31717319015)`. -/
def tailBranch131378 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31717319015) (Tr.node (17179869184, 30257018825) (Tr.node (17179869184,
    29608862728) (Tr.node (17179869184, 29450135013) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505740048) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393755285) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966274876) (Tr.node (17179869184,
    29478113699) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367988) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409137627) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131379 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131378 tailBranch123698

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131380 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127539 tailBranch131379

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31715990344)`. -/
def tailBranch131393 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31715990344) (Tr.node (17179869184, 30256249027) (Tr.node (17179869184,
    29608833042) (Tr.node (17179869184, 29450134943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505721699) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393665889) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966144869) (Tr.node (17179869184,
    29478070016) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367968) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409128630) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131394 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131393 tailBranch123713

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131395 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127554 tailBranch131394

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31714663761)`. -/
def tailBranch131408 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31714663761) (Tr.node (17179869184, 30255479693) (Tr.node (17179869184,
    29608803363) (Tr.node (17179869184, 29450134873) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505703352) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393576503) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29966014911) (Tr.node (17179869184,
    29478026340) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367947) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409119634) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131409 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131408 tailBranch123728

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131410 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127569 tailBranch131409

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31713339258)`. -/
def tailBranch131423 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31713339258) (Tr.node (17179869184, 30254895742) (Tr.node (17179869184,
    29608760917) (Tr.node (17179869184, 29450134496) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505689435) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393491729) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965921520) (Tr.node (17179869184,
    29477976773) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367590) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409110639) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131424 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131423 tailBranch123743

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131425 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127584 tailBranch131424

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31712881308)`. -/
def tailBranch131438 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31712881308) (Tr.node (17179869184, 30254127453) (Tr.node (17179869184,
    29608731251) (Tr.node (17179869184, 29450133566) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505671096) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393402361) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965858650) (Tr.node (17179869184,
    29477933108) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367234) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409103304) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131439 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131438 tailBranch123758

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131440 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch127599 tailBranch131439

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31712424074)`. -/
def tailBranch131453 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31712424074) (Tr.node (17179869184, 30253149844) (Tr.node (17179869184,
    29608712078) (Tr.node (17179869184, 29450133189) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505647727) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393313002) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965820264) (Tr.node (17179869184,
    29477894970) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367213) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409097460) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131454 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131453 tailBranch123773

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802317817)`. -/
def tailBranch131455 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802317817) tailBranch127614 tailBranch131454

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711967553)`. -/
def tailBranch131468 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711967553) (Tr.node (17179869184, 30252172824) (Tr.node (17179869184,
    29608692910) (Tr.node (17179869184, 29450132811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505624363) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393223653) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965781892) (Tr.node (17179869184,
    29477856838) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551367193) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409091617) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131469 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131468 tailBranch123788

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41802171118)`. -/
def tailBranch131470 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41802171118) tailBranch127629 tailBranch131469

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711925444)`. -/
def tailBranch131483 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711925444) (Tr.node (17179869184, 30251196389) (Tr.node (17179869184,
    29608681945) (Tr.node (17179869184, 29450131882) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505595365) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393129591) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965761972) (Tr.node (17179869184,
    29477813195) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366413) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409085775) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131484 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131483 tailBranch123803

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778980782)`. -/
def tailBranch131485 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778980782) tailBranch127644 tailBranch131484

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711855860)`. -/
def tailBranch131498 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711855860) (Tr.node (17179869184, 30250220541) (Tr.node (17179869184,
    29608662790) (Tr.node (17179869184, 29450131505) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505572008) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29393040259) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965754501) (Tr.node (17179869184,
    29477769557) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551366392) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409081253) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131499 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131498 tailBranch123818

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41778865018)`. -/
def tailBranch131500 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41778865018) tailBranch127659 tailBranch131499

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31711321027)`. -/
def tailBranch131513 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31711321027) (Tr.node (17179869184, 30249011350) (Tr.node (17179869184,
    29608651829) (Tr.node (17179869184, 29450131435) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505553681) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392946217) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965747033) (Tr.node (17179869184,
    29477731441) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551365613) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409075413) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131514 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131513 tailBranch123833

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41749513580)`. -/
def tailBranch131515 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41749513580) tailBranch127674 tailBranch131514

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31710787025)`. -/
def tailBranch131528 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31710787025) (Tr.node (17179869184, 30247802883) (Tr.node (17179869184,
    29608640872) (Tr.node (17179869184, 29450131365) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505535356) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392852184) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965739567) (Tr.node (17179869184,
    29477693330) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551364833) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409069572) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131529 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131528 tailBranch123848

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720383665)`. -/
def tailBranch131530 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720383665) tailBranch127689 tailBranch131529

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31709357193)`. -/
def tailBranch131543 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31709357193) (Tr.node (17179869184, 30246336724) (Tr.node (17179869184,
    29608629917) (Tr.node (17179869184, 29450131358) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505512013) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392753322) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965738556) (Tr.node (17179869184,
    29477649713) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551362203) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409065052) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131544 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131543 tailBranch123863

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41720213760)`. -/
def tailBranch131545 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41720213760) tailBranch127704 tailBranch131544

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31706603859)`. -/
def tailBranch131558 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31706603859) (Tr.node (17179869184, 30244588341) (Tr.node (17179869184,
    29608618965) (Tr.node (17179869184, 29450131169) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505488674) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392659308) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965738038) (Tr.node (17179869184,
    29477611613) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551356632) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409060532) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131559 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131558 tailBranch123878

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41699975431)`. -/
def tailBranch131560 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41699975431) tailBranch127719 tailBranch131559

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31702103325)`. -/
def tailBranch131573 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31702103325) (Tr.node (17179869184, 30243123774) (Tr.node (17179869184,
    29608599846) (Tr.node (17179869184, 29450131162) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505459714) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392570019) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965737520) (Tr.node (17179869184,
    29477568010) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551351062) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409057163) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131574 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131573 tailBranch123893

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41679886464)`. -/
def tailBranch131575 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41679886464) tailBranch127734 tailBranch131574

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31697609731)`. -/
def tailBranch131588 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31697609731) (Tr.node (17179869184, 30241660084) (Tr.node (17179869184,
    29608580731) (Tr.node (17179869184, 29450131155) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505430758) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392480739) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965737002) (Tr.node (17179869184,
    29477524414) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551345494) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409053794) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131589 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131588 tailBranch123908

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659944670)`. -/
def tailBranch131590 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659944670) tailBranch127749 tailBranch131589

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31694864391)`. -/
def tailBranch131603 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31694864391) (Tr.node (17179869184, 30240454494) (Tr.node (17179869184,
    29608561622) (Tr.node (17179869184, 29450131085) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505401808) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392396060) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965731040) (Tr.node (17179869184,
    29477474949) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551342865) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409051407) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131604 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131603 tailBranch123923

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41659854772)`. -/
def tailBranch131605 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41659854772) tailBranch127764 tailBranch131604

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31692123272)`. -/
def tailBranch131618 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31692123272) (Tr.node (17179869184, 30239249625) (Tr.node (17179869184,
    29608550677) (Tr.node (17179869184, 29450130709) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505378482) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392315860) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965713711) (Tr.node (17179869184,
    29477419246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551337299) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409048039) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131619 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131618 tailBranch123938

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41634890113)`. -/
def tailBranch131620 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41634890113) tailBranch127779 tailBranch131619

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31687656353)`. -/
def tailBranch131633 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31687656353) (Tr.node (17179869184, 30238045474) (Tr.node (17179869184,
    29608531580) (Tr.node (17179869184, 29450130639) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505349543) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392240016) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965679107) (Tr.node (17179869184,
    29477363551) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551327710) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409043522) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131634 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131633 tailBranch123953

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41542236021)`. -/
def tailBranch131635 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41542236021) tailBranch127794 tailBranch131634

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31683196280)`. -/
def tailBranch131648 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31683196280) (Tr.node (17179869184, 30236842042) (Tr.node (17179869184,
    29608512489) (Tr.node (17179869184, 29450130569) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505320608) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392164179) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965644516) (Tr.node (17179869184,
    29477307864) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551318124) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409039006) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131649 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131648 tailBranch123968

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41450241394)`. -/
def tailBranch131650 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41450241394) tailBranch127809 tailBranch131649

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31676605189)`. -/
def tailBranch131663 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31676605189) (Tr.node (17179869184, 30235383356) (Tr.node (17179869184,
    29608493402) (Tr.node (17179869184, 29450130499) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505285460) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392092576) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965627196) (Tr.node (17179869184,
    29477258426) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551303431) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409035639) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131664 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131663 tailBranch123983

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41425154676)`. -/
def tailBranch131665 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41425154676) tailBranch127824 tailBranch131664

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31667476680)`. -/
def tailBranch131678 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31667476680) (Tr.node (17179869184, 30234181213) (Tr.node (17179869184,
    29608474321) (Tr.node (17179869184, 29450130492) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505243496) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29392016755) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965592639) (Tr.node (17179869184,
    29477214861) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551288742) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409031124) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131679 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131678 tailBranch123998

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41424914378)`. -/
def tailBranch131680 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41424914378) tailBranch127839 tailBranch131679

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31660902133)`. -/
def tailBranch131693 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31660902133) (Tr.node (17179869184, 30233210559) (Tr.node (17179869184,
    29608444859) (Tr.node (17179869184, 29450130422) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505201539) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391936598) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965534968) (Tr.node (17179869184,
    29477176799) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551279160) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409026610) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131694 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131693 tailBranch124013

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41409190848)`. -/
def tailBranch131695 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41409190848) tailBranch127854 tailBranch131694

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31654337600)`. -/
def tailBranch131708 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31654337600) (Tr.node (17179869184, 30232240483) (Tr.node (17179869184,
    29608415405) (Tr.node (17179869184, 29450130352) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505159589) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391856449) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965477318) (Tr.node (17179869184,
    29477138741) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551269579) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409022096) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131709 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131708 tailBranch124028

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41393576131)`. -/
def tailBranch131710 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41393576131) tailBranch127869 tailBranch131709

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131711 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131710 tailBranch129790

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31647783051)`. -/
def tailBranch131723 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31647783051) (Tr.node (17179869184, 30231270984) (Tr.node (17179869184,
    29608373338) (Tr.node (17179869184, 29450130282) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505110229) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391776308) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965442784) (Tr.node (17179869184,
    29477105811) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551260001) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409018730) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131724 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131723 tailBranch124043

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41324686109)`. -/
def tailBranch131725 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41324686109) tailBranch127884 tailBranch131724

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131726 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131725 tailBranch129805

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31638722455)`. -/
def tailBranch131738 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31638722455) (Tr.node (17179869184, 30230302062) (Tr.node (17179869184,
    29608316426) (Tr.node (17179869184, 29450130275) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505060876) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391700516) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965425464) (Tr.node (17179869184,
    29477067766) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551245328) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409015364) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131739 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131738 tailBranch124058

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41166203321)`. -/
def tailBranch131740 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41166203321) tailBranch127899 tailBranch131739

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131741 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131740 tailBranch129820

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31626760449)`. -/
def tailBranch131753 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31626760449) (Tr.node (17179869184, 30229333715) (Tr.node (17179869184,
    29608242439) (Tr.node (17179869184, 29450130088) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29505018946) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391624733) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965390963) (Tr.node (17179869184,
    29477024238) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551235752) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409010852) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131754 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131753 tailBranch124073

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 41008795001)`. -/
def tailBranch131755 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 41008795001) tailBranch127914 tailBranch131754

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131756 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131755 tailBranch129835

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31614816553)`. -/
def tailBranch131768 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31614816553) (Tr.node (17179869184, 30228365942) (Tr.node (17179869184,
    29608168472) (Tr.node (17179869184, 29450129901) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504977023) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391548957) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965356474) (Tr.node (17179869184,
    29476980716) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551226179) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409006341) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131769 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131768 tailBranch124088

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40852446677)`. -/
def tailBranch131770 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40852446677) tailBranch127929 tailBranch131769

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131771 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131770 tailBranch129850

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31599589773)`. -/
def tailBranch131783 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31599589773) (Tr.node (17179869184, 30227603508) (Tr.node (17179869184,
    29608075214) (Tr.node (17179869184, 29450129894) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504941913) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391468850) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965321999) (Tr.node (17179869184,
    29476942686) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551211517) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409002976) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131784 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131783 tailBranch124103

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40783983280)`. -/
def tailBranch131785 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40783983280) tailBranch127944 tailBranch131784

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131786 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131785 tailBranch129865

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31587677259)`. -/
def tailBranch131798 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31587677259) (Tr.node (17179869184, 30226637012) (Tr.node (17179869184,
    29608001282) (Tr.node (17179869184, 29450129887) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504906809) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391384292) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965264534) (Tr.node (17179869184,
    29476899178) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551190690) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29409000590) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131799 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131798 tailBranch124118

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40715974792)`. -/
def tailBranch131800 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40715974792) tailBranch127959 tailBranch131799

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131801 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131800 tailBranch129880

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31572501634)`. -/
def tailBranch131813 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31572501634) (Tr.node (17179869184, 30225875367) (Tr.node (17179869184,
    29607927369) (Tr.node (17179869184, 29450129700) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504877911) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391295163) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965178264) (Tr.node (17179869184,
    29476861159) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551176033) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408997227) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131814 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131813 tailBranch124133

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40699045548)`. -/
def tailBranch131815 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40699045548) tailBranch127974 tailBranch131814

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131816 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131815 tailBranch129895

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31557348848)`. -/
def tailBranch131828 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31557348848) (Tr.node (17179869184, 30225114173) (Tr.node (17179869184,
    29607853476) (Tr.node (17179869184, 29450129513) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504849017) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391206044) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29965092025) (Tr.node (17179869184,
    29476823145) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551161379) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408993863) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131829 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131828 tailBranch124148

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40682227316)`. -/
def tailBranch131830 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40682227316) tailBranch127989 tailBranch131829

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131831 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131830 tailBranch129910

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31538561302)`. -/
def tailBranch131843 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31538561302) (Tr.node (17179869184, 30224533056) (Tr.node (17179869184,
    29607796641) (Tr.node (17179869184, 29450129506) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504825721) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391121510) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29964971203) (Tr.node (17179869184,
    29476790246) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551146729) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408989355) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131844 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131843 tailBranch124163

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665518650)`. -/
def tailBranch131845 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665518650) tailBranch128004 tailBranch131844

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131846 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131845 tailBranch129925

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31519801944)`. -/
def tailBranch131858 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31519801944) (Tr.node (17179869184, 30223952283) (Tr.node (17179869184,
    29607754621) (Tr.node (17179869184, 29450129319) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504807421) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29391036985) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29964810011) (Tr.node (17179869184,
    29476762093) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551125923) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408985992) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131859 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131858 tailBranch124178

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40665510789)`. -/
def tailBranch131860 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40665510789) tailBranch128019 tailBranch131859

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131861 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131860 tailBranch129940

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31504706915)`. -/
def tailBranch131873 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31504706915) (Tr.node (17179869184, 30223526973) (Tr.node (17179869184,
    29607697820) (Tr.node (17179869184, 29450128711) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504789123) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390947894) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29964602678) (Tr.node (17179869184,
    29476733943) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551097888) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408981485) .nil .nil) .nil)))

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131874 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131873 tailBranch124193

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 40649224561)`. -/
def tailBranch131875 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 40649224561) tailBranch128034 tailBranch131874

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(1, 0)`. -/
def tailBranch131876 : Tr (ℕ × ℕ) :=
  Tr.node (1, 0) tailBranch131875 tailBranch129955

/-- Shared subtree of the rounded tail-weight table.
Its root entry is `(17179869184, 31489634466)`. -/
def tailBranch131888 : Tr (ℕ × ℕ) :=
  Tr.node (17179869184, 31489634466) (Tr.node (17179869184, 30223101914) (Tr.node (17179869184,
    29607641035) (Tr.node (17179869184, 29450128102) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node
    (17179869184, 29504770828) .nil .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29390858811) .nil
    .nil) .nil))) (Tr.node (1, 0) (Tr.node (17179869184, 29964395422) (Tr.node (17179869184,
    29476705798) .nil .nil) .nil) (Tr.node (1, 0) (Tr.node (17179869184, 29551069859) .nil .nil)
    (Tr.node (1, 0) (Tr.node (17179869184, 29408976978) .nil .nil) .nil)))

end TernaryGoldbach.MinorArcs.G2TailNum
