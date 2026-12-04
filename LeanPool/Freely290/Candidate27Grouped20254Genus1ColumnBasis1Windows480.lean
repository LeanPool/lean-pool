/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 480

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 480 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W480 : List ℕ :=
  [freelyPackedNat%[
      0x80048000c00004000008f800019200003ffc0000080ff,
      0xf8000002001000003ff000000107f80001000081ffc000801f00002000103fff
    ],
    freelyPackedNat%[
        0x80048000c00004000100f800018200003ffc0000000ff,
        0xf8000003000002003ff000200007f80001800001ffc000c01f00003000003fff
      ],
    freelyPackedNat%[
        0x80048000c00004001000f800018220003ffc0000400ff,
        0xf8000002008000003ff000001007f80001002001ffc000801f00002004003fff
      ],
    freelyPackedNat%[
        0x80048000d00004000400f800018200003ffc0000010ff,
        0xf8000002080000003ff000020007f80001080001ffc000801f00002100003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf800000800000001bff000408007f80004020001ffc001101f00008040003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000000213ff000400087f80004000041ffc001011f00008000083fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000100ff,
        0xf8000008002000013ff000400407f80004000201ffc001001f00008000403fff
      ],
    freelyPackedNat%[
        0x400008800200000018000f800000208003ffc0000020ff,
        0xf8400000300080003ff200040007f90000100001ffc800001f20000200003fff
      ],
    freelyPackedNat%[
        0x400008806000000008000f800100208003ffc0040000ff,
        0xf8400080000080003ff201000007f90020000001ffc800001f20040000003fff
      ],
    freelyPackedNat%[
        0x400008c00000000008000f88000020c003ffc0000000ff,
        0xf8600000000880003ff200000007f98000000001ffcc00001f30000000003fff
      ],
    freelyPackedNat%[
        0x420008800000000008800f820000208003ffc8000000ff,
        0xf8480000000080003ff280000007f92000000001ffc800001f24000000003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240103ffc0003808ff,
        0xf8000000070000003ff000010007f80000048001ffc000081f00000090003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000090f800000340003ffc0003008ff,
        0xf8000010060000003ff000010007f80008040001ffc002001f00010080003fff
      ],
    freelyPackedNat%[
        0x2000008000004002100200f800402200403ffc0084000ff,
        0xf8000000400008003ff000080007f80080200001ffc010001f00100400003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800001003ff00010000ff80000400011ffc000209f00000800023fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800001007ff000100007f80000400009ffc000205f00000800013fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 480 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W480C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x80048000c00004000008f800019200003ffc0000080ff,
      0xf8000002001000003ff000000107f80001000081ffc000801f00002000103fff
    ],
          freelyPackedNat%[
              0x80048000c00004000100f800018200003ffc0000000ff,
              0xf8000003000002003ff000200007f80001800001ffc000c01f00003000003fff
            ],
          freelyPackedNat%[
              0x80048000c00004001000f800018220003ffc0000400ff,
              0xf8000002008000003ff000001007f80001002001ffc000801f00002004003fff
            ],
          freelyPackedNat%[
              0x80048000d00004000400f800018200003ffc0000010ff,
              0xf8000002080000003ff000020007f80001080001ffc000801f00002100003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf800000800000001bff000408007f80004020001ffc001101f00008040003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000000213ff000400087f80004000041ffc001011f00008000083fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000100ff,
              0xf8000008002000013ff000400407f80004000201ffc001001f00008000403fff
            ],
          freelyPackedNat%[
              0x400008800200000018000f800000208003ffc0000020ff,
              0xf8400000300080003ff200040007f90000100001ffc800001f20000200003fff
            ],
          freelyPackedNat%[
              0x400008806000000008000f800100208003ffc0040000ff,
              0xf8400080000080003ff201000007f90020000001ffc800001f20040000003fff
            ],
          freelyPackedNat%[
              0x400008c00000000008000f88000020c003ffc0000000ff,
              0xf8600000000880003ff200000007f98000000001ffcc00001f30000000003fff
            ],
          freelyPackedNat%[
              0x420008800000000008800f820000208003ffc8000000ff,
              0xf8480000000080003ff280000007f92000000001ffc800001f24000000003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240103ffc0003808ff,
              0xf8000000070000003ff000010007f80000048001ffc000081f00000090003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000090f800000340003ffc0003008ff,
              0xf8000010060000003ff000010007f80008040001ffc002001f00010080003fff
            ],
          freelyPackedNat%[
              0x2000008000004002100200f800402200403ffc0084000ff,
              0xf8000000400008003ff000080007f80080200001ffc010001f00100400003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800001003ff00010000ff80000400011ffc000209f00000800023fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800001007ff000100007f80000400009ffc000205f00000800013fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 480 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W480Code (i : Fin 16) : ℕ :=
  (#[275, 947, 527, 779, 697, 235, 361, 837, 1215, 1635, 1551, 605, 740, 870, 147, 105] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W480L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W480Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W480R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W480Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W480Common :
    candidate27Grouped20254Genus1ColumnBasis1W480.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W480Enough :
    candidate27Grouped20254Genus1ColumnBasis1W480.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W480
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W480C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W480L
    candidate27Grouped20254Genus1ColumnBasis1W480R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 496 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W496 : List ℕ :=
  [freelyPackedNat%[
      0x4008208000000200000020f800004200203ffc0008000ff,
      0xf8000000800001803ff000100007f80000401001ffc000241f00000802003fff
    ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800101003ff000100027f80000400003ffc000201f00000800007fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800201003ff000100007f80000400005ffc000203f0000080000bfff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800401003ff000100207f80000400101ffc000201f00000800203fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008004ff,
        0xf8000000804001003ff000100007f80000400801ffc000201f00000801003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000021f800004200203ffc0008000ff,
        0xf8000000800001003ff000100047f80000400021ffc000201f00000800043fff
      ],
    freelyPackedNat%[
        0x4008208000000200000022f800004200203ffc0008000ff,
        0xf8000000800001003ff000102007f80000404001ffc000201f00000808003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000024f800004200203ffc0008000ff,
        0xf8000000800001003ff000104007f80000410001ffc000201f00000820003fff
      ],
    freelyPackedNat%[
        0x8000088000004408000200f800400280403ffc0090000ff,
        0xf8000004000008003ff000000007f80082000001ffc010001f00104000003fff
      ],
    freelyPackedNat%[
        0xa00008800000040a100000f800002280003ffc0014000ff,
        0xf8000004400000003ff000080007f80002200001ffc000001f00004400003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200103ffc0000800ff,
        0xf8000100010000023ff002000007f80040008001ffc008081f00080010003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000010f800200300003ffc0000000ff,
        0xf8000110000000023ff002000007f80048000001ffc00a001f00090000003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600083ffc0000200ff,
        0xf8010000000040403ff020000807f80800000401ffc100021f01000000803fff
      ],
    freelyPackedNat%[
        0x20000108080040000000008f800001600003ffc0000080ff,
        0xf8010000001040003ff020000107f80800000081ffc100001f01000000103fff
      ],
    freelyPackedNat%[
        0x20000108080040000000100f800000600003ffc0000000ff,
        0xf8010001000042003ff020200007f80800800001ffc100401f01001000003fff
      ],
    freelyPackedNat%[
        0x20000108080040000001000f800000620003ffc0000400ff,
        0xf8010000008040003ff020001007f80800002001ffc100001f01000004003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 496 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W496C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x4008208000000200000020f800004200203ffc0008000ff,
      0xf8000000800001803ff000100007f80000401001ffc000241f00000802003fff
    ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800101003ff000100027f80000400003ffc000201f00000800007fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800201003ff000100007f80000400005ffc000203f0000080000bfff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800401003ff000100207f80000400101ffc000201f00000800203fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008004ff,
              0xf8000000804001003ff000100007f80000400801ffc000201f00000801003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000021f800004200203ffc0008000ff,
              0xf8000000800001003ff000100047f80000400021ffc000201f00000800043fff
            ],
          freelyPackedNat%[
              0x4008208000000200000022f800004200203ffc0008000ff,
              0xf8000000800001003ff000102007f80000404001ffc000201f00000808003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000024f800004200203ffc0008000ff,
              0xf8000000800001003ff000104007f80000410001ffc000201f00000820003fff
            ],
          freelyPackedNat%[
              0x8000088000004408000200f800400280403ffc0090000ff,
              0xf8000004000008003ff000000007f80082000001ffc010001f00104000003fff
            ],
          freelyPackedNat%[
              0xa00008800000040a100000f800002280003ffc0014000ff,
              0xf8000004400000003ff000080007f80002200001ffc000001f00004400003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200103ffc0000800ff,
              0xf8000100010000023ff002000007f80040008001ffc008081f00080010003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000010f800200300003ffc0000000ff,
              0xf8000110000000023ff002000007f80048000001ffc00a001f00090000003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600083ffc0000200ff,
              0xf8010000000040403ff020000807f80800000401ffc100021f01000000803fff
            ],
          freelyPackedNat%[
              0x20000108080040000000008f800001600003ffc0000080ff,
              0xf8010000001040003ff020000107f80800000081ffc100001f01000000103fff
            ],
          freelyPackedNat%[
              0x20000108080040000000100f800000600003ffc0000000ff,
              0xf8010001000042003ff020200007f80800800001ffc100401f01001000003fff
            ],
          freelyPackedNat%[
              0x20000108080040000001000f800000620003ffc0000400ff,
              0xf8010000008040003ff020001007f80800002001ffc100001f01000004003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 496 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W496Code (i : Fin 16) : ℕ :=
  (#[483, 21, 63, 315, 441, 189, 567, 651, 1038, 864, 617, 1121, 412, 286, 958, 538] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W496L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W496Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W496R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W496Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W496Common :
    candidate27Grouped20254Genus1ColumnBasis1W496.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W496Enough :
    candidate27Grouped20254Genus1ColumnBasis1W496.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W496
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W496C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W496L
    candidate27Grouped20254Genus1ColumnBasis1W496R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 512 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W512 : List ℕ :=
  [freelyPackedNat%[
      0x20000108080140000000400f800000600003ffc0000010ff,
      0xf8010000080040003ff020020007f80800080001ffc100001f01000100003fff
    ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf810000000000008bff100008007f84000020001ffc200101f08000040003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000000283ff100000087f84000000041ffc200011f08000000083fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000100ff,
        0xf8100000002000083ff100000407f84000000201ffc200001f08000000403fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc000002000c3ffc0000200ff,
        0xfc000000000000503ff800000807fc0000000401ffe000021f80000000803fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000008fc00001200043ffc0000080ff,
        0xfc000000001000103ff800000107fc0000000081ffe000001f80000000103fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000100fc00000200043ffc0000000ff,
        0xfc000001000002103ff800200007fc0000800001ffe000401f80001000003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000001000fc00000220043ffc0000400ff,
        0xfc000000008000103ff800001007fc0000002001ffe000001f80000004003fff
      ],
    freelyPackedNat%[
        0x20080000c000100000000400fc00000200043ffc0000010ff,
        0xfc000000080000103ff800020007fc0000080001ffe000001f80000100003fff
      ],
    freelyPackedNat%[
        0x10008100200000010000f810000202003ffc4000022ff,
        0xf8060000300000003ff040040007f81000100001ffc000001f02000200003fff
      ],
    freelyPackedNat%[
        0x10008106000000000000f810100202003ffc4040002ff,
        0xf8060080000000003ff041000007f81020000001ffc000001f02040000003fff
      ],
    freelyPackedNat%[
        0x10008500000000000000f890000206003ffc4000002ff,
        0xf8260000000800003ff040000007f89000000001ffc400001f12000000003fff
      ],
    freelyPackedNat%[
        0x30008100000000000800f830000202003ffcc000002ff,
        0xf80e0000000000003ff0c0000007f83000000001ffc000001f06000000003fff
      ],
    freelyPackedNat%[
        0x80048000e00004010000f800018200003ffc0000020ff,
        0xf8000002300000003ff000040007f80001100001ffc000801f00002200003fff
      ],
    freelyPackedNat%[
        0x80048006c00004000000f800118200003ffc0040000ff,
        0xf8000082000000003ff001000007f80021000001ffc000801f00042000003fff
      ],
    freelyPackedNat%[
        0x80048400c00004000000f880018204003ffc0000000ff,
        0xf8200002000800003ff000000007f88001000001ffc400801f10002000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 512 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W512C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20000108080140000000400f800000600003ffc0000010ff,
      0xf8010000080040003ff020020007f80800080001ffc100001f01000100003fff
    ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf810000000000008bff100008007f84000020001ffc200101f08000040003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000000283ff100000087f84000000041ffc200011f08000000083fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000100ff,
              0xf8100000002000083ff100000407f84000000201ffc200001f08000000403fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc000002000c3ffc0000200ff,
              0xfc000000000000503ff800000807fc0000000401ffe000021f80000000803fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000008fc00001200043ffc0000080ff,
              0xfc000000001000103ff800000107fc0000000081ffe000001f80000000103fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000100fc00000200043ffc0000000ff,
              0xfc000001000002103ff800200007fc0000800001ffe000401f80001000003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000001000fc00000220043ffc0000400ff,
              0xfc000000008000103ff800001007fc0000002001ffe000001f80000004003fff
            ],
          freelyPackedNat%[
              0x20080000c000100000000400fc00000200043ffc0000010ff,
              0xfc000000080000103ff800020007fc0000080001ffe000001f80000100003fff
            ],
          freelyPackedNat%[
              0x10008100200000010000f810000202003ffc4000022ff,
              0xf8060000300000003ff040040007f81000100001ffc000001f02000200003fff
            ],
          freelyPackedNat%[
              0x10008106000000000000f810100202003ffc4040002ff,
              0xf8060080000000003ff041000007f81020000001ffc000001f02040000003fff
            ],
          freelyPackedNat%[
              0x10008500000000000000f890000206003ffc4000002ff,
              0xf8260000000800003ff040000007f89000000001ffc400001f12000000003fff
            ],
          freelyPackedNat%[
              0x30008100000000000800f830000202003ffcc000002ff,
              0xf80e0000000000003ff0c0000007f83000000001ffc000001f06000000003fff
            ],
          freelyPackedNat%[
              0x80048000e00004010000f800018200003ffc0000020ff,
              0xf8000002300000003ff000040007f80001100001ffc000801f00002200003fff
            ],
          freelyPackedNat%[
              0x80048006c00004000000f800118200003ffc0040000ff,
              0xf8000082000000003ff001000007f80021000001ffc000801f00042000003fff
            ],
          freelyPackedNat%[
              0x80048400c00004000000f880018204003ffc0000000ff,
              0xf8200002000800003ff000000007f88001000001ffc400801f10002000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 512 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W512Code (i : Fin 16) : ℕ :=
  (#[790, 709, 247, 373, 419, 293, 965, 545, 797, 833, 1211, 1508, 1506, 821, 994, 1004] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W512L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W512Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W512R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W512Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W512Common :
    candidate27Grouped20254Genus1ColumnBasis1W512.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W512Enough :
    candidate27Grouped20254Genus1ColumnBasis1W512.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W512
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W512C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W512L
    candidate27Grouped20254Genus1ColumnBasis1W512R (by decide +kernel)

end Freely290
