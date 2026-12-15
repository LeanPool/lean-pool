/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 528

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 528 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W528 : List ℕ :=
  [freelyPackedNat%[
      0xa0048000c00004000800f820018200003ffc8000000ff,
      0xf8080002000000003ff080000007f82001000001ffc000801f04002000003fff
    ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200123ffc0000800ff,
        0xf8000008010000013ff000400007f80004008001ffc001081f00008010003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20010f800020300023ffc0000000ff,
        0xf8000018000000013ff000400007f8000c000001ffc003001f00018000003fff
      ],
    freelyPackedNat%[
        0x400008800004000008200f800400208403ffc0080000ff,
        0xf8400000000088003ff200000007f90080000001ffc810001f20100000003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240083ffc0003208ff,
        0xf8000000060000403ff000010807f80000040401ffc000021f00000080803fff
      ],
    freelyPackedNat%[
        0x1000008000000001000088f800001240003ffc0003088ff,
        0xf8000000061000003ff000010107f80000040081ffc000001f00000080103fff
      ],
    freelyPackedNat%[
        0x1000008000000001000180f800000240003ffc0003008ff,
        0xf8000001060002003ff000210007f80000840001ffc000401f00001080003fff
      ],
    freelyPackedNat%[
        0x1000008000000001001080f800000260003ffc0003408ff,
        0xf8000000068000003ff000011007f80000042001ffc000001f00000084003fff
      ],
    freelyPackedNat%[
        0x1000008000100001000480f800000240003ffc0003018ff,
        0xf80000000e0000003ff000030007f800000c0001ffc000001f00000180003fff
      ],
    freelyPackedNat%[
        0x2400008800000002108000f800002208003ffc0004000ff,
        0xf8400000400080003ff200080007f90000200001ffc800001f20000400003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf800000080000100bff000108007f80000420001ffc000301f00000840003fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008000ff,
        0xf8000000800001203ff000100087f80000400041ffc000211f00000800083fff
      ],
    freelyPackedNat%[
        0x4008208000000200000020f800004200203ffc0008100ff,
        0xf8000000802001003ff000100407f80000400201ffc000201f00000800403fff
      ],
    freelyPackedNat%[
        0x8400088800000408008000f800000288003ffc0010000ff,
        0xf8400004000080003ff200000007f90002000001ffc800001f20004000003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200083ffc0000200ff,
        0xf8000100000000423ff002000807f80040000401ffc008021f00080000803fff
      ],
    freelyPackedNat%[
        0x10000808000000070000008f800201200003ffc0000080ff,
        0xf8000100001000023ff002000107f80040000081ffc008001f00080000103fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 528 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W528C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0xa0048000c00004000800f820018200003ffc8000000ff,
      0xf8080002000000003ff080000007f82001000001ffc000801f04002000003fff
    ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200123ffc0000800ff,
              0xf8000008010000013ff000400007f80004008001ffc001081f00008010003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20010f800020300023ffc0000000ff,
              0xf8000018000000013ff000400007f8000c000001ffc003001f00018000003fff
            ],
          freelyPackedNat%[
              0x400008800004000008200f800400208403ffc0080000ff,
              0xf8400000000088003ff200000007f90080000001ffc810001f20100000003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240083ffc0003208ff,
              0xf8000000060000403ff000010807f80000040401ffc000021f00000080803fff
            ],
          freelyPackedNat%[
              0x1000008000000001000088f800001240003ffc0003088ff,
              0xf8000000061000003ff000010107f80000040081ffc000001f00000080103fff
            ],
          freelyPackedNat%[
              0x1000008000000001000180f800000240003ffc0003008ff,
              0xf8000001060002003ff000210007f80000840001ffc000401f00001080003fff
            ],
          freelyPackedNat%[
              0x1000008000000001001080f800000260003ffc0003408ff,
              0xf8000000068000003ff000011007f80000042001ffc000001f00000084003fff
            ],
          freelyPackedNat%[
              0x1000008000100001000480f800000240003ffc0003018ff,
              0xf80000000e0000003ff000030007f800000c0001ffc000001f00000180003fff
            ],
          freelyPackedNat%[
              0x2400008800000002108000f800002208003ffc0004000ff,
              0xf8400000400080003ff200080007f90000200001ffc800001f20000400003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf800000080000100bff000108007f80000420001ffc000301f00000840003fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008000ff,
              0xf8000000800001203ff000100087f80000400041ffc000211f00000800083fff
            ],
          freelyPackedNat%[
              0x4008208000000200000020f800004200203ffc0008100ff,
              0xf8000000802001003ff000100407f80000400201ffc000201f00000800403fff
            ],
          freelyPackedNat%[
              0x8400088800000408008000f800000288003ffc0010000ff,
              0xf8400004000080003ff200000007f90002000001ffc800001f20004000003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200083ffc0000200ff,
              0xf8000100000000423ff002000807f80040000401ffc008021f00080000803fff
            ],
          freelyPackedNat%[
              0x10000808000000070000008f800201200003ffc0000080ff,
              0xf8000100001000023ff002000107f80040000081ffc008001f00080000103fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 528 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W528Code (i : Fin 16) : ℕ :=
  (#[1002, 613, 1076, 1299, 395, 269, 736, 521, 732, 879, 693, 231, 357, 1047, 407, 281] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W528L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W528Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W528R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W528Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W528Common :
    candidate27Grouped20254Genus1ColumnBasis1W528.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W528Enough :
    candidate27Grouped20254Genus1ColumnBasis1W528.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W528
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W528C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W528L
    candidate27Grouped20254Genus1ColumnBasis1W528R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 544 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W544 : List ℕ :=
  [freelyPackedNat%[
      0x10000808000000070000100f800200200003ffc0000000ff,
      0xf8000101000002023ff002200007f80040800001ffc008401f00081000003fff
    ],
    freelyPackedNat%[
        0x10000808000000070001000f800200220003ffc0000400ff,
        0xf8000100008000023ff002001007f80040002001ffc008001f00080004003fff
      ],
    freelyPackedNat%[
        0x10000808000100070000400f800200200003ffc0000010ff,
        0xf8000100080000023ff002020007f80040080001ffc008001f00080100003fff
      ],
    freelyPackedNat%[
        0x20000108080240000010000f800000600003ffc0000020ff,
        0xf8010000300040003ff020040007f80800100001ffc100001f01000200003fff
      ],
    freelyPackedNat%[
        0x20000108086040000000000f800100600003ffc0040000ff,
        0xf8010080000040003ff021000007f80820000001ffc100001f01040000003fff
      ],
    freelyPackedNat%[
        0x20000108480040000000000f880000604003ffc0000000ff,
        0xf8210000000840003ff020000007f88800000001ffc500001f11000000003fff
      ],
    freelyPackedNat%[
        0x20020108080040000000800f820000600003ffc8000000ff,
        0xf8090000000040003ff0a0000007f82800000001ffc100001f05000000003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00113ffd0000800ff,
        0xf8100000010000083ff100000007f84000008001ffc200081f08000010003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000010f840000b00013ffd0000000ff,
        0xf8100010000000083ff100000007f84008000001ffc202001f08010000003fff
      ],
    freelyPackedNat%[
        0x20080000c000200000010000fc00000200043ffc0000020ff,
        0xfc000000300000103ff800040007fc0000100001ffe000001f80000200003fff
      ],
    freelyPackedNat%[
        0x20080000c006000000000000fc00100200043ffc0040000ff,
        0xfc000080000000103ff801000007fc0020000001ffe000001f80040000003fff
      ],
    freelyPackedNat%[
        0x20080000c400000000000000fc80000204043ffc0000000ff,
        0xfc200000000800103ff800000007fc8000000001ffe400001f90000000003fff
      ],
    freelyPackedNat%[
        0x20082000c000000000000800fc20000200043ffc8000000ff,
        0xfc080000000000103ff880000007fc2000000001ffe000001f84000000003fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000004003ff00080000ff80010000011ffc004009f00020000023fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000004007ff000800007f80010000009ffc004005f00020000013fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000004803ff000800007f80010001001ffc004041f00020002003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 544 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W544C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x10000808000000070000100f800200200003ffc0000000ff,
      0xf8000101000002023ff002200007f80040800001ffc008401f00081000003fff
    ],
          freelyPackedNat%[
              0x10000808000000070001000f800200220003ffc0000400ff,
              0xf8000100008000023ff002001007f80040002001ffc008001f00080004003fff
            ],
          freelyPackedNat%[
              0x10000808000100070000400f800200200003ffc0000010ff,
              0xf8000100080000023ff002020007f80040080001ffc008001f00080100003fff
            ],
          freelyPackedNat%[
              0x20000108080240000010000f800000600003ffc0000020ff,
              0xf8010000300040003ff020040007f80800100001ffc100001f01000200003fff
            ],
          freelyPackedNat%[
              0x20000108086040000000000f800100600003ffc0040000ff,
              0xf8010080000040003ff021000007f80820000001ffc100001f01040000003fff
            ],
          freelyPackedNat%[
              0x20000108480040000000000f880000604003ffc0000000ff,
              0xf8210000000840003ff020000007f88800000001ffc500001f11000000003fff
            ],
          freelyPackedNat%[
              0x20020108080040000000800f820000600003ffc8000000ff,
              0xf8090000000040003ff0a0000007f82800000001ffc100001f05000000003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00113ffd0000800ff,
              0xf8100000010000083ff100000007f84000008001ffc200081f08000010003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000010f840000b00013ffd0000000ff,
              0xf8100010000000083ff100000007f84008000001ffc202001f08010000003fff
            ],
          freelyPackedNat%[
              0x20080000c000200000010000fc00000200043ffc0000020ff,
              0xfc000000300000103ff800040007fc0000100001ffe000001f80000200003fff
            ],
          freelyPackedNat%[
              0x20080000c006000000000000fc00100200043ffc0040000ff,
              0xfc000080000000103ff801000007fc0020000001ffe000001f80040000003fff
            ],
          freelyPackedNat%[
              0x20080000c400000000000000fc80000204043ffc0000000ff,
              0xfc200000000800103ff800000007fc8000000001ffe400001f90000000003fff
            ],
          freelyPackedNat%[
              0x20082000c000000000000800fc20000200043ffc8000000ff,
              0xfc080000000000103ff880000007fc2000000001ffe000001f84000000003fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000004003ff00080000ff80010000011ffc004009f00020000023fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000004007ff000800007f80010000009ffc004005f00020000013fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000004803ff000800007f80010001001ffc004041f00020002003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 544 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W544Code (i : Fin 16) : ℕ :=
  (#[953, 533, 785, 832, 1210, 1466, 1464, 625, 1129, 839, 1217, 1637, 1553, 153, 111,
          489] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W544L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W544Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W544R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W544Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W544Common :
    candidate27Grouped20254Genus1ColumnBasis1W544.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W544Enough :
    candidate27Grouped20254Genus1ColumnBasis1W544.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W544
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W544C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W544L
    candidate27Grouped20254Genus1ColumnBasis1W544R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 560 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W560 : List ℕ :=
  [freelyPackedNat%[
      0x408001003000040040f8000c0200003ffc0020000ff,
      0xf8000060000104003ff000800027f80010000003ffc004001f00020000007fff
    ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000204003ff000800007f80010000005ffc004003f0002000000bfff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020000ff,
        0xf8000060000404003ff000800207f80010000101ffc004001f00020000203fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200003ffc0020004ff,
        0xf8000060004004003ff000800007f80010000801ffc004001f00020001003fff
      ],
    freelyPackedNat%[
        0x408001003000040041f8000c0200003ffc0020000ff,
        0xf8000060000004003ff000800047f80010000021ffc004001f00020000043fff
      ],
    freelyPackedNat%[
        0x408001003000040042f8000c0200003ffc0020000ff,
        0xf8000060000004003ff000802007f80010004001ffc004001f00020008003fff
      ],
    freelyPackedNat%[
        0x408001003000040044f8000c0200003ffc0020000ff,
        0xf8000060000004003ff000804007f80010010001ffc004001f00020020003fff
      ],
    freelyPackedNat%[
        0x10008100004000000200f810400202403ffc4080002ff,
        0xf8060000000008003ff040000007f81080000001ffc010001f02100000003fff
      ],
    freelyPackedNat%[
        0x80048000c04004000200f800418200403ffc0080000ff,
        0xf8000002000008003ff000000007f80081000001ffc010801f00102000003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f8000202000a3ffc0000200ff,
        0xf8000008000000413ff000400807f80004000401ffc001021f00008000803fff
      ],
    freelyPackedNat%[
        0x100008000000800c20008f800021200023ffc0000080ff,
        0xf8000008001000013ff000400107f80004000081ffc001001f00008000103fff
      ],
    freelyPackedNat%[
        0x100008000000800c20100f800020200023ffc0000000ff,
        0xf8000009000002013ff000600007f80004800001ffc001401f00009000003fff
      ],
    freelyPackedNat%[
        0x100008000000800c21000f800020220023ffc0000400ff,
        0xf8000008008000013ff000401007f80004002001ffc001001f00008004003fff
      ],
    freelyPackedNat%[
        0x100008000100800c20400f800020200023ffc0000010ff,
        0xf8000008080000013ff000420007f80004080001ffc001001f00008100003fff
      ],
    freelyPackedNat%[
        0x1000008000200001010080f800000240003ffc0003028ff,
        0xf8000000360000003ff000050007f80000140001ffc000001f00000280003fff
      ],
    freelyPackedNat%[
        0x1000008006000001000080f800100240003ffc0043008ff,
        0xf8000080060000003ff001010007f80020040001ffc000001f00040080003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 560 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W560C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x408001003000040040f8000c0200003ffc0020000ff,
      0xf8000060000104003ff000800027f80010000003ffc004001f00020000007fff
    ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000204003ff000800007f80010000005ffc004003f0002000000bfff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020000ff,
              0xf8000060000404003ff000800207f80010000101ffc004001f00020000203fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200003ffc0020004ff,
              0xf8000060004004003ff000800007f80010000801ffc004001f00020001003fff
            ],
          freelyPackedNat%[
              0x408001003000040041f8000c0200003ffc0020000ff,
              0xf8000060000004003ff000800047f80010000021ffc004001f00020000043fff
            ],
          freelyPackedNat%[
              0x408001003000040042f8000c0200003ffc0020000ff,
              0xf8000060000004003ff000802007f80010004001ffc004001f00020008003fff
            ],
          freelyPackedNat%[
              0x408001003000040044f8000c0200003ffc0020000ff,
              0xf8000060000004003ff000804007f80010010001ffc004001f00020020003fff
            ],
          freelyPackedNat%[
              0x10008100004000000200f810400202403ffc4080002ff,
              0xf8060000000008003ff040000007f81080000001ffc010001f02100000003fff
            ],
          freelyPackedNat%[
              0x80048000c04004000200f800418200403ffc0080000ff,
              0xf8000002000008003ff000000007f80081000001ffc010801f00102000003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f8000202000a3ffc0000200ff,
              0xf8000008000000413ff000400807f80004000401ffc001021f00008000803fff
            ],
          freelyPackedNat%[
              0x100008000000800c20008f800021200023ffc0000080ff,
              0xf8000008001000013ff000400107f80004000081ffc001001f00008000103fff
            ],
          freelyPackedNat%[
              0x100008000000800c20100f800020200023ffc0000000ff,
              0xf8000009000002013ff000600007f80004800001ffc001401f00009000003fff
            ],
          freelyPackedNat%[
              0x100008000000800c21000f800020220023ffc0000400ff,
              0xf8000008008000013ff000401007f80004002001ffc001001f00008004003fff
            ],
          freelyPackedNat%[
              0x100008000100800c20400f800020200023ffc0000010ff,
              0xf8000008080000013ff000420007f80004080001ffc001001f00008100003fff
            ],
          freelyPackedNat%[
              0x1000008000200001010080f800000240003ffc0003028ff,
              0xf8000000360000003ff000050007f80000140001ffc000001f00000280003fff
            ],
          freelyPackedNat%[
              0x1000008006000001000080f800100240003ffc0043008ff,
              0xf8000080060000003ff001010007f80020040001ffc000001f00040080003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 560 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W560Code (i : Fin 16) : ℕ :=
  (#[27, 69, 321, 447, 195, 573, 657, 1295, 996, 403, 277, 949, 529, 781, 733, 742] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W560L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W560Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W560R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W560Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W560Common :
    candidate27Grouped20254Genus1ColumnBasis1W560.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W560Enough :
    candidate27Grouped20254Genus1ColumnBasis1W560.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W560
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W560C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W560L
    candidate27Grouped20254Genus1ColumnBasis1W560R (by decide +kernel)

end Freely290
