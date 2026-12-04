/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 576

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 576 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W576 : List ℕ :=
  [freelyPackedNat%[
      0x1000008400000001000080f880000244003ffc0003008ff,
      0xf8200000060800003ff000010007f88000040001ffc400001f10000080003fff
    ],
    freelyPackedNat%[
        0x1020008000000001000880f820000240003ffc8003008ff,
        0xf8080000060000003ff080010007f82000040001ffc000001f04000080003fff
      ],
    freelyPackedNat%[
        0x2010008100000002100000f810002202003ffc4004002ff,
        0xf8060000400000003ff040080007f81000200001ffc000001f02000400003fff
      ],
    freelyPackedNat%[
        0x2080048000c00006100000f80001a200003ffc0004000ff,
        0xf8000002400000003ff000080007f80001200001ffc000801f00002400003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200303ffc0008800ff,
        0xf8000000810001003ff000100007f80000408001ffc000281f00000810003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000030f800004300203ffc0008000ff,
        0xf8000010800001003ff000100007f80008400001ffc002201f00010800003fff
      ],
    freelyPackedNat%[
        0x8010088100000408000000f810000282003ffc4010002ff,
        0xf8060004000000003ff040000007f81002000001ffc000001f02004000003fff
      ],
    freelyPackedNat%[
        0x80800c8000c0040c000000f800018280003ffc0010000ff,
        0xf8000006000000003ff000000007f80003000001ffc000801f00006000003fff
      ],
    freelyPackedNat%[
        0x10000808000200070010000f800200200003ffc0000020ff,
        0xf8000100300000023ff002040007f80040100001ffc008001f00080200003fff
      ],
    freelyPackedNat%[
        0x10000808006000070000000f800300200003ffc0040000ff,
        0xf8000180000000023ff003000007f80060000001ffc008001f000c0000003fff
      ],
    freelyPackedNat%[
        0x10000808400000070000000f880200204003ffc0000000ff,
        0xf8200100000800023ff002000007f88040000001ffc408001f10080000003fff
      ],
    freelyPackedNat%[
        0x10020808000000070000800f820200200003ffc8000000ff,
        0xf8080100000000023ff082000007f82040000001ffc008001f04080000003fff
      ],
    freelyPackedNat%[
        0x20000108080044000000200f800400600403ffc0080000ff,
        0xf8010000000048003ff020000007f80880000001ffc110001f01100000003fff
      ],
    freelyPackedNat%[
        0x22000108080040002100000f800002600003ffc0004000ff,
        0xf8010000400040003ff020080007f80800200001ffc100001f01000400003fff
      ],
    freelyPackedNat%[
        0x28000188080040408000000f800000680003ffc0010000ff,
        0xf8010004000040003ff020000007f80802000001ffc100001f01004000003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00093ffd0000200ff,
        0xf8100000000000483ff100000807f84000000401ffc200021f08000000803fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 576 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W576C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x1000008400000001000080f880000244003ffc0003008ff,
      0xf8200000060800003ff000010007f88000040001ffc400001f10000080003fff
    ],
          freelyPackedNat%[
              0x1020008000000001000880f820000240003ffc8003008ff,
              0xf8080000060000003ff080010007f82000040001ffc000001f04000080003fff
            ],
          freelyPackedNat%[
              0x2010008100000002100000f810002202003ffc4004002ff,
              0xf8060000400000003ff040080007f81000200001ffc000001f02000400003fff
            ],
          freelyPackedNat%[
              0x2080048000c00006100000f80001a200003ffc0004000ff,
              0xf8000002400000003ff000080007f80001200001ffc000801f00002400003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200303ffc0008800ff,
              0xf8000000810001003ff000100007f80000408001ffc000281f00000810003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000030f800004300203ffc0008000ff,
              0xf8000010800001003ff000100007f80008400001ffc002201f00010800003fff
            ],
          freelyPackedNat%[
              0x8010088100000408000000f810000282003ffc4010002ff,
              0xf8060004000000003ff040000007f81002000001ffc000001f02004000003fff
            ],
          freelyPackedNat%[
              0x80800c8000c0040c000000f800018280003ffc0010000ff,
              0xf8000006000000003ff000000007f80003000001ffc000801f00006000003fff
            ],
          freelyPackedNat%[
              0x10000808000200070010000f800200200003ffc0000020ff,
              0xf8000100300000023ff002040007f80040100001ffc008001f00080200003fff
            ],
          freelyPackedNat%[
              0x10000808006000070000000f800300200003ffc0040000ff,
              0xf8000180000000023ff003000007f80060000001ffc008001f000c0000003fff
            ],
          freelyPackedNat%[
              0x10000808400000070000000f880200204003ffc0000000ff,
              0xf8200100000800023ff002000007f88040000001ffc408001f10080000003fff
            ],
          freelyPackedNat%[
              0x10020808000000070000800f820200200003ffc8000000ff,
              0xf8080100000000023ff082000007f82040000001ffc008001f04080000003fff
            ],
          freelyPackedNat%[
              0x20000108080044000000200f800400600403ffc0080000ff,
              0xf8010000000048003ff020000007f80880000001ffc110001f01100000003fff
            ],
          freelyPackedNat%[
              0x22000108080040002100000f800002600003ffc0004000ff,
              0xf8010000400040003ff020080007f80800200001ffc100001f01000400003fff
            ],
          freelyPackedNat%[
              0x28000188080040408000000f800000680003ffc0010000ff,
              0xf8010004000040003ff020000007f80802000001ffc100001f01004000003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00093ffd0000200ff,
              0xf8100000000000483ff100000807f84000000401ffc200021f08000000803fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 576 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W576Code (i : Fin 16) : ℕ :=
  (#[752, 750, 875, 863, 609, 908, 1043, 990, 827, 1205, 1256, 1254, 1294, 874, 1042,
          415] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W576L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W576Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W576R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W576Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W576Common :
    candidate27Grouped20254Genus1ColumnBasis1W576.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W576Enough :
    candidate27Grouped20254Genus1ColumnBasis1W576.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W576
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W576C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W576L
    candidate27Grouped20254Genus1ColumnBasis1W576R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 592 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W592 : List ℕ :=
  [freelyPackedNat%[
      0x40000008200080000000008f840001a00013ffd0000080ff,
      0xf8100000001000083ff100000107f84000000081ffc200001f08000000103fff
    ],
    freelyPackedNat%[
        0x40000008200080000000100f840000a00013ffd0000000ff,
        0xf8100001000002083ff100200007f84000800001ffc200401f08001000003fff
      ],
    freelyPackedNat%[
        0x40000008200080000001000f840000a20013ffd0000400ff,
        0xf8100000008000083ff100001007f84000002001ffc200001f08000004003fff
      ],
    freelyPackedNat%[
        0x40000008200180000000400f840000a00013ffd0000010ff,
        0xf8100000080000083ff100020007f84000080001ffc200001f08000100003fff
      ],
    freelyPackedNat%[
        0x20080000c000004000000200fc00400200443ffc0080000ff,
        0xfc000000000008103ff800000007fc0080000001ffe010001f80100000003fff
      ],
    freelyPackedNat%[
        0x20280000c000000002100000fc00002200043ffc0004000ff,
        0xfc000000400000103ff800080007fc0000200001ffe000001f80000400003fff
      ],
    freelyPackedNat%[
        0x20880008c000000408000000fc00000280043ffc0010000ff,
        0xfc000004000000103ff800000007fc0002000001ffe000001f80004000003fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf800006000000400bff000808007f80010020001ffc004101f00020040003fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000004203ff000800087f80010000041ffc004011f00020000083fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020100ff,
        0xf8000060002004003ff000800407f80010000201ffc004001f00020000403fff
      ],
    freelyPackedNat%[
        0x100008000200800c30000f800020200023ffc0000020ff,
        0xf8000008300000013ff000440007f80004100001ffc001001f00008200003fff
      ],
    freelyPackedNat%[
        0x100008006000800c20000f800120200023ffc0040000ff,
        0xf8000088000000013ff001400007f80024000001ffc001001f00048000003fff
      ],
    freelyPackedNat%[
        0x100008400000800c20000f880020204023ffc0000000ff,
        0xf8200008000800013ff000400007f88004000001ffc401001f10008000003fff
      ],
    freelyPackedNat%[
        0x120008000000800c20800f820020200023ffc8000000ff,
        0xf8080008000000013ff080400007f82004000001ffc001001f04008000003fff
      ],
    freelyPackedNat%[
        0x410008900000000008000f81000020a003ffc4000002ff,
        0xf8460000000080003ff240000007f91000000001ffc800001f22000000003fff
      ],
    freelyPackedNat%[
        0x480048800c00004008000f800018208003ffc0000000ff,
        0xf8400002000080003ff200000007f90001000001ffc800801f20002000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 592 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W592C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x40000008200080000000008f840001a00013ffd0000080ff,
      0xf8100000001000083ff100000107f84000000081ffc200001f08000000103fff
    ],
          freelyPackedNat%[
              0x40000008200080000000100f840000a00013ffd0000000ff,
              0xf8100001000002083ff100200007f84000800001ffc200401f08001000003fff
            ],
          freelyPackedNat%[
              0x40000008200080000001000f840000a20013ffd0000400ff,
              0xf8100000008000083ff100001007f84000002001ffc200001f08000004003fff
            ],
          freelyPackedNat%[
              0x40000008200180000000400f840000a00013ffd0000010ff,
              0xf8100000080000083ff100020007f84000080001ffc200001f08000100003fff
            ],
          freelyPackedNat%[
              0x20080000c000004000000200fc00400200443ffc0080000ff,
              0xfc000000000008103ff800000007fc0080000001ffe010001f80100000003fff
            ],
          freelyPackedNat%[
              0x20280000c000000002100000fc00002200043ffc0004000ff,
              0xfc000000400000103ff800080007fc0000200001ffe000001f80000400003fff
            ],
          freelyPackedNat%[
              0x20880008c000000408000000fc00000280043ffc0010000ff,
              0xfc000004000000103ff800000007fc0002000001ffe000001f80004000003fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf800006000000400bff000808007f80010020001ffc004101f00020040003fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000004203ff000800087f80010000041ffc004011f00020000083fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020100ff,
              0xf8000060002004003ff000800407f80010000201ffc004001f00020000403fff
            ],
          freelyPackedNat%[
              0x100008000200800c30000f800020200023ffc0000020ff,
              0xf8000008300000013ff000440007f80004100001ffc001001f00008200003fff
            ],
          freelyPackedNat%[
              0x100008006000800c20000f800120200023ffc0040000ff,
              0xf8000088000000013ff001400007f80024000001ffc001001f00048000003fff
            ],
          freelyPackedNat%[
              0x100008400000800c20000f880020204023ffc0000000ff,
              0xf8200008000800013ff000400007f88004000001ffc401001f10008000003fff
            ],
          freelyPackedNat%[
              0x120008000000800c20800f820020200023ffc8000000ff,
              0xf8080008000000013ff080400007f82004000001ffc001001f04008000003fff
            ],
          freelyPackedNat%[
              0x410008900000000008000f81000020a003ffc4000002ff,
              0xf8460000000080003ff240000007f91000000001ffc800001f22000000003fff
            ],
          freelyPackedNat%[
              0x480048800c00004008000f800018208003ffc0000000ff,
              0xf8400002000080003ff200000007f90001000001ffc800801f20002000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 592 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W592Code (i : Fin 16) : ℕ :=
  (#[289, 961, 541, 793, 1301, 881, 1049, 699, 237, 363, 823, 1078, 1088, 1086, 1509,
          1005] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W592L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W592Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W592R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W592Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W592Common :
    candidate27Grouped20254Genus1ColumnBasis1W592.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W592Enough :
    candidate27Grouped20254Genus1ColumnBasis1W592.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W592
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W592C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W592L
    candidate27Grouped20254Genus1ColumnBasis1W592R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 608 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W608 : List ℕ :=
  [freelyPackedNat%[
      0x1000008000004001000280f800400240403ffc0083008ff,
      0xf8000000060008003ff000010007f80080040001ffc010001f00100080003fff
    ],
    freelyPackedNat%[
        0x3000008000000003100080f800002240003ffc0007008ff,
        0xf8000000460000003ff000090007f80000240001ffc000001f00000480003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200283ffc0008200ff,
        0xf8000000800001403ff000100807f80000400401ffc000221f00000800803fff
      ],
    freelyPackedNat%[
        0x4008208000000200000028f800005200203ffc0008080ff,
        0xf8000000801001003ff000100107f80000400081ffc000201f00000800103fff
      ],
    freelyPackedNat%[
        0x4008208000000200000120f800004200203ffc0008000ff,
        0xf8000001800003003ff000300007f80000c00001ffc000601f00001800003fff
      ],
    freelyPackedNat%[
        0x4008208000000200001020f800004220203ffc0008400ff,
        0xf8000000808001003ff000101007f80000402001ffc000201f00000804003fff
      ],
    freelyPackedNat%[
        0x4008208000100200000420f800004200203ffc0008010ff,
        0xf8000000880001003ff000120007f80000480001ffc000201f00000900003fff
      ],
    freelyPackedNat%[
        0x9000088000000409000080f8000002c0003ffc0013008ff,
        0xf8000004060000003ff000010007f80002040001ffc000001f00004080003fff
      ],
    freelyPackedNat%[
        0x10000808000004070000200f800600200403ffc0080000ff,
        0xf8000100000008023ff002000007f800c0000001ffc018001f00180000003fff
      ],
    freelyPackedNat%[
        0x12000808000000072100000f800202200003ffc0004000ff,
        0xf8000100400000023ff002080007f80040200001ffc008001f00080400003fff
      ],
    freelyPackedNat%[
        0x18000888000000478000000f800200280003ffc0010000ff,
        0xf8000104000000023ff002000007f80042000001ffc008001f00084000003fff
      ],
    freelyPackedNat%[
        0x20400108880040000008000f800000608003ffc0000000ff,
        0xf84100000000c0003ff220000007f90800000001ffc900001f21000000003fff
      ],
    freelyPackedNat%[
        0x40000008200280000010000f840000a00013ffd0000020ff,
        0xf8100000300000083ff100040007f84000100001ffc200001f08000200003fff
      ],
    freelyPackedNat%[
        0x40000008206080000000000f840100a00013ffd0040000ff,
        0xf8100080000000083ff101000007f84020000001ffc200001f08040000003fff
      ],
    freelyPackedNat%[
        0x40000008600080000000000f8c0000a04013ffd0000000ff,
        0xf8300000000800083ff100000007f8c000000001ffc600001f18000000003fff
      ],
    freelyPackedNat%[
        0x40020008200080000000800f860000a00013ffd8000000ff,
        0xf8180000000000083ff180000007f86000000001ffc200001f0c000000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 608 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W608C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x1000008000004001000280f800400240403ffc0083008ff,
      0xf8000000060008003ff000010007f80080040001ffc010001f00100080003fff
    ],
          freelyPackedNat%[
              0x3000008000000003100080f800002240003ffc0007008ff,
              0xf8000000460000003ff000090007f80000240001ffc000001f00000480003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200283ffc0008200ff,
              0xf8000000800001403ff000100807f80000400401ffc000221f00000800803fff
            ],
          freelyPackedNat%[
              0x4008208000000200000028f800005200203ffc0008080ff,
              0xf8000000801001003ff000100107f80000400081ffc000201f00000800103fff
            ],
          freelyPackedNat%[
              0x4008208000000200000120f800004200203ffc0008000ff,
              0xf8000001800003003ff000300007f80000c00001ffc000601f00001800003fff
            ],
          freelyPackedNat%[
              0x4008208000000200001020f800004220203ffc0008400ff,
              0xf8000000808001003ff000101007f80000402001ffc000201f00000804003fff
            ],
          freelyPackedNat%[
              0x4008208000100200000420f800004200203ffc0008010ff,
              0xf8000000880001003ff000120007f80000480001ffc000201f00000900003fff
            ],
          freelyPackedNat%[
              0x9000088000000409000080f8000002c0003ffc0013008ff,
              0xf8000004060000003ff000010007f80002040001ffc000001f00004080003fff
            ],
          freelyPackedNat%[
              0x10000808000004070000200f800600200403ffc0080000ff,
              0xf8000100000008023ff002000007f800c0000001ffc018001f00180000003fff
            ],
          freelyPackedNat%[
              0x12000808000000072100000f800202200003ffc0004000ff,
              0xf8000100400000023ff002080007f80040200001ffc008001f00080400003fff
            ],
          freelyPackedNat%[
              0x18000888000000478000000f800200280003ffc0010000ff,
              0xf8000104000000023ff002000007f80042000001ffc008001f00084000003fff
            ],
          freelyPackedNat%[
              0x20400108880040000008000f800000608003ffc0000000ff,
              0xf84100000000c0003ff220000007f90800000001ffc900001f21000000003fff
            ],
          freelyPackedNat%[
              0x40000008200280000010000f840000a00013ffd0000020ff,
              0xf8100000300000083ff100040007f84000100001ffc200001f08000200003fff
            ],
          freelyPackedNat%[
              0x40000008206080000000000f840100a00013ffd0040000ff,
              0xf8100080000000083ff101000007f84020000001ffc200001f08040000003fff
            ],
          freelyPackedNat%[
              0x40000008600080000000000f8c0000a04013ffd0000000ff,
              0xf8300000000800083ff100000007f8c000000001ffc600001f18000000003fff
            ],
          freelyPackedNat%[
              0x40020008200080000000800f860000a00013ffd8000000ff,
              0xf8180000000000083ff180000007f86000000001ffc200001f0c000000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 608 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W608Code (i : Fin 16) : ℕ :=
  (#[744, 734, 399, 273, 904, 525, 777, 738, 1248, 869, 1037, 1467, 835, 1213, 1592,
          1549] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W608L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W608Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W608R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W608Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W608Common :
    candidate27Grouped20254Genus1ColumnBasis1W608.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W608Enough :
    candidate27Grouped20254Genus1ColumnBasis1W608.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W608
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W608C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W608L
    candidate27Grouped20254Genus1ColumnBasis1W608R (by decide +kernel)

end Freely290
