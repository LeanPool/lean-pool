/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 432

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 432 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W432 : List ℕ :=
  [freelyPackedNat%[
      0x100008000000800c20000f800020200023ffc0000000ff,
      0xf8000008000000017ff000400007f80004000009ffc001005f00008000013fff
    ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000000813ff000400007f80004001001ffc001041f00008002003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000100013ff000400027f80004000003ffc001001f00008000007fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000200013ff000400007f80004000005ffc001003f0000800000bfff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000400013ff000400207f80004000101ffc001001f00008000203fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000004ff,
        0xf8000008004000013ff000400007f80004000801ffc001001f00008001003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20001f800020200023ffc0000000ff,
        0xf8000008000000013ff000400047f80004000021ffc001001f00008000043fff
      ],
    freelyPackedNat%[
        0x100008000000800c20002f800020200023ffc0000000ff,
        0xf8000008000000013ff000402007f80004004001ffc001001f00008008003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20004f800020200023ffc0000000ff,
        0xf8000008000000013ff000404007f80004010001ffc001001f00008020003fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208083ffc0000200ff,
        0xf8400000000080403ff200000807f90000000401ffc800021f20000000803fff
      ],
    freelyPackedNat%[
        0x400008800000000008008f800001208003ffc0000080ff,
        0xf8400000001080003ff200000107f90000000081ffc800001f20000000103fff
      ],
    freelyPackedNat%[
        0x400008800000000008100f800000208003ffc0000000ff,
        0xf8400001000082003ff200200007f90000800001ffc800401f20001000003fff
      ],
    freelyPackedNat%[
        0x400008800000000009000f800000228003ffc0000400ff,
        0xf8400000008080003ff200001007f90000002001ffc800001f20000004003fff
      ],
    freelyPackedNat%[
        0x400008800100000008400f800000208003ffc0000010ff,
        0xf8400000080080003ff200020007f90000080001ffc800001f20000100003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf800000006000000bff000018007f80000060001ffc000101f000000c0003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060000203ff000010087f80000040041ffc000011f00000080083fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 432 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W432C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x100008000000800c20000f800020200023ffc0000000ff,
      0xf8000008000000017ff000400007f80004000009ffc001005f00008000013fff
    ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000000813ff000400007f80004001001ffc001041f00008002003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000100013ff000400027f80004000003ffc001001f00008000007fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000200013ff000400007f80004000005ffc001003f0000800000bfff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000400013ff000400207f80004000101ffc001001f00008000203fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000004ff,
              0xf8000008004000013ff000400007f80004000801ffc001001f00008001003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20001f800020200023ffc0000000ff,
              0xf8000008000000013ff000400047f80004000021ffc001001f00008000043fff
            ],
          freelyPackedNat%[
              0x100008000000800c20002f800020200023ffc0000000ff,
              0xf8000008000000013ff000402007f80004004001ffc001001f00008008003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20004f800020200023ffc0000000ff,
              0xf8000008000000013ff000404007f80004010001ffc001001f00008020003fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208083ffc0000200ff,
              0xf8400000000080403ff200000807f90000000401ffc800021f20000000803fff
            ],
          freelyPackedNat%[
              0x400008800000000008008f800001208003ffc0000080ff,
              0xf8400000001080003ff200000107f90000000081ffc800001f20000000103fff
            ],
          freelyPackedNat%[
              0x400008800000000008100f800000208003ffc0000000ff,
              0xf8400001000082003ff200200007f90000800001ffc800401f20001000003fff
            ],
          freelyPackedNat%[
              0x400008800000000009000f800000228003ffc0000400ff,
              0xf8400000008080003ff200001007f90000002001ffc800001f20000004003fff
            ],
          freelyPackedNat%[
              0x400008800100000008400f800000208003ffc0000010ff,
              0xf8400000080080003ff200020007f90000080001ffc800001f20000100003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf800000006000000bff000018007f80000060001ffc000101f000000c0003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060000203ff000010087f80000040041ffc000011f00000080083fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 432 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W432Code (i : Fin 16) : ℕ :=
  (#[109, 487, 25, 67, 319, 445, 193, 571, 655, 417, 291, 963, 543, 795, 689, 227] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W432L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W432Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W432R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W432Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W432Common :
    candidate27Grouped20254Genus1ColumnBasis1W432.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W432Enough :
    candidate27Grouped20254Genus1ColumnBasis1W432.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W432
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W432C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W432L
    candidate27Grouped20254Genus1ColumnBasis1W432R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 448 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W448 : List ℕ :=
  [freelyPackedNat%[
      0x1000008000000001000080f800000240003ffc0003108ff,
      0xf8000000062000003ff000010407f80000040201ffc000001f00000080403fff
    ],
    freelyPackedNat%[
        0x2000008000200002110000f800002200003ffc0004020ff,
        0xf8000000700000003ff0000c0007f80000300001ffc000001f00000600003fff
      ],
    freelyPackedNat%[
        0x2000008006000002100000f800102200003ffc0044000ff,
        0xf8000080400000003ff001080007f80020200001ffc000001f00040400003fff
      ],
    freelyPackedNat%[
        0x2000008400000002100000f880002204003ffc0004000ff,
        0xf8200000400800003ff000080007f88000200001ffc400001f10000400003fff
      ],
    freelyPackedNat%[
        0x2020008000000002100800f820002200003ffc8004000ff,
        0xf8080000400000003ff080080007f82000200001ffc000001f04000400003fff
      ],
    freelyPackedNat%[
        0x8000088000200408010000f800000280003ffc0010020ff,
        0xf8000004300000003ff000040007f80002100001ffc000001f00004200003fff
      ],
    freelyPackedNat%[
        0x8000088006000408000000f800100280003ffc0050000ff,
        0xf8000084000000003ff001000007f80022000001ffc000001f00044000003fff
      ],
    freelyPackedNat%[
        0x8000088400000408000000f880000284003ffc0010000ff,
        0xf8200004000800003ff000000007f88002000001ffc400001f10004000003fff
      ],
    freelyPackedNat%[
        0x8020088000000408000800f820000280003ffc8010000ff,
        0xf8080004000000003ff080000007f82002000001ffc000001f04004000003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf800010000000002bff002008007f80040020001ffc008101f00080040003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000000223ff002000087f80040000041ffc008011f00080000083fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000100ff,
        0xf8000100002000023ff002000407f80040000201ffc008001f00080000403fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600103ffc0000800ff,
        0xf8010000010040003ff020000007f80800008001ffc100081f01000010003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000010f800000700003ffc0000000ff,
        0xf8010010000040003ff020000007f80808000001ffc102001f01010000003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000000083ff10000000ff84000000011ffc200009f08000000023fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000000087ff100000007f84000000009ffc200005f08000000013fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 448 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W448C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x1000008000000001000080f800000240003ffc0003108ff,
      0xf8000000062000003ff000010407f80000040201ffc000001f00000080403fff
    ],
          freelyPackedNat%[
              0x2000008000200002110000f800002200003ffc0004020ff,
              0xf8000000700000003ff0000c0007f80000300001ffc000001f00000600003fff
            ],
          freelyPackedNat%[
              0x2000008006000002100000f800102200003ffc0044000ff,
              0xf8000080400000003ff001080007f80020200001ffc000001f00040400003fff
            ],
          freelyPackedNat%[
              0x2000008400000002100000f880002204003ffc0004000ff,
              0xf8200000400800003ff000080007f88000200001ffc400001f10000400003fff
            ],
          freelyPackedNat%[
              0x2020008000000002100800f820002200003ffc8004000ff,
              0xf8080000400000003ff080080007f82000200001ffc000001f04000400003fff
            ],
          freelyPackedNat%[
              0x8000088000200408010000f800000280003ffc0010020ff,
              0xf8000004300000003ff000040007f80002100001ffc000001f00004200003fff
            ],
          freelyPackedNat%[
              0x8000088006000408000000f800100280003ffc0050000ff,
              0xf8000084000000003ff001000007f80022000001ffc000001f00044000003fff
            ],
          freelyPackedNat%[
              0x8000088400000408000000f880000284003ffc0010000ff,
              0xf8200004000800003ff000000007f88002000001ffc400001f10004000003fff
            ],
          freelyPackedNat%[
              0x8020088000000408000800f820000280003ffc8010000ff,
              0xf8080004000000003ff080000007f82002000001ffc000001f04004000003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf800010000000002bff002008007f80040020001ffc008101f00080040003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000000223ff002000087f80040000041ffc008011f00080000083fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000100ff,
              0xf8000100002000023ff002000407f80040000201ffc008001f00080000403fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600103ffc0000800ff,
              0xf8010000010040003ff020000007f80800008001ffc100081f01000010003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000010f800000700003ffc0000000ff,
              0xf8010010000040003ff020000007f80808000001ffc102001f01010000003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000000083ff10000000ff84000000011ffc200009f08000000023fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000000087ff100000007f84000000009ffc200005f08000000013fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 448 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W448Code (i : Fin 16) : ℕ :=
  (#[353, 818, 868, 878, 876, 822, 1036, 1046, 1044, 701, 239, 365, 622, 1126, 163, 121] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W448L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W448Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W448R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W448Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W448Common :
    candidate27Grouped20254Genus1ColumnBasis1W448.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W448Enough :
    candidate27Grouped20254Genus1ColumnBasis1W448.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W448
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W448C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W448L
    candidate27Grouped20254Genus1ColumnBasis1W448R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 464 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W464 : List ℕ :=
  [freelyPackedNat%[
      0x40000008200080000000000f840000a00013ffd0000000ff,
      0xf8100000000000883ff100000007f84000001001ffc200041f08000002003fff
    ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000100083ff100000027f84000000003ffc200001f08000000007fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000200083ff100000007f84000000005ffc200003f0800000000bfff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000000ff,
        0xf8100000000400083ff100000207f84000000101ffc200001f08000000203fff
      ],
    freelyPackedNat%[
        0x40000008200080000000000f840000a00013ffd0000004ff,
        0xf8100000004000083ff100000007f84000000801ffc200001f08000001003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000001f840000a00013ffd0000000ff,
        0xf8100000000000083ff100000047f84000000021ffc200001f08000000043fff
      ],
    freelyPackedNat%[
        0x40000008200080000000002f840000a00013ffd0000000ff,
        0xf8100000000000083ff100002007f84000004001ffc200001f08000008003fff
      ],
    freelyPackedNat%[
        0x40000008200080000000004f840000a00013ffd0000000ff,
        0xf8100000000000083ff100004007f84000010001ffc200001f08000020003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200143ffc0000800ff,
        0xfc000000010000103ff800000007fc0000008001ffe000081f80000010003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000010fc00000300043ffc0000000ff,
        0xfc000010000000103ff800000007fc0008000001ffe002001f80010000003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202083ffc4000202ff,
        0xf8060000000000403ff040000807f81000000401ffc000021f02000000803fff
      ],
    freelyPackedNat%[
        0x10008100000000000008f810001202003ffc4000082ff,
        0xf8060000001000003ff040000107f81000000081ffc000001f02000000103fff
      ],
    freelyPackedNat%[
        0x10008100000000000100f810000202003ffc4000002ff,
        0xf8060001000002003ff040200007f81000800001ffc000401f02001000003fff
      ],
    freelyPackedNat%[
        0x10008100000000001000f810000222003ffc4000402ff,
        0xf8060000008000003ff040001007f81000002001ffc000001f02000004003fff
      ],
    freelyPackedNat%[
        0x10008100100000000400f810000202003ffc4000012ff,
        0xf8060000080000003ff040020007f81000080001ffc000001f02000100003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200083ffc0000200ff,
        0xf8000002000000403ff000000807f80001000401ffc000821f00002000803fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 464 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W464C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x40000008200080000000000f840000a00013ffd0000000ff,
      0xf8100000000000883ff100000007f84000001001ffc200041f08000002003fff
    ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000100083ff100000027f84000000003ffc200001f08000000007fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000200083ff100000007f84000000005ffc200003f0800000000bfff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000000ff,
              0xf8100000000400083ff100000207f84000000101ffc200001f08000000203fff
            ],
          freelyPackedNat%[
              0x40000008200080000000000f840000a00013ffd0000004ff,
              0xf8100000004000083ff100000007f84000000801ffc200001f08000001003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000001f840000a00013ffd0000000ff,
              0xf8100000000000083ff100000047f84000000021ffc200001f08000000043fff
            ],
          freelyPackedNat%[
              0x40000008200080000000002f840000a00013ffd0000000ff,
              0xf8100000000000083ff100002007f84000004001ffc200001f08000008003fff
            ],
          freelyPackedNat%[
              0x40000008200080000000004f840000a00013ffd0000000ff,
              0xf8100000000000083ff100004007f84000010001ffc200001f08000020003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200143ffc0000800ff,
              0xfc000000010000103ff800000007fc0000008001ffe000081f80000010003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000010fc00000300043ffc0000000ff,
              0xfc000010000000103ff800000007fc0008000001ffe002001f80010000003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202083ffc4000202ff,
              0xf8060000000000403ff040000807f81000000401ffc000021f02000000803fff
            ],
          freelyPackedNat%[
              0x10008100000000000008f810001202003ffc4000082ff,
              0xf8060000001000003ff040000107f81000000081ffc000001f02000000103fff
            ],
          freelyPackedNat%[
              0x10008100000000000100f810000202003ffc4000002ff,
              0xf8060001000002003ff040200007f81000800001ffc000401f02001000003fff
            ],
          freelyPackedNat%[
              0x10008100000000001000f810000222003ffc4000402ff,
              0xf8060000008000003ff040001007f81000002001ffc000001f02000004003fff
            ],
          freelyPackedNat%[
              0x10008100100000000400f810000202003ffc4000012ff,
              0xf8060000080000003ff040020007f81000080001ffc000001f02000100003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200083ffc0000200ff,
              0xf8000002000000403ff000000807f80001000401ffc000821f00002000803fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 464 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W464Code (i : Fin 16) : ℕ :=
  (#[499, 37, 79, 331, 457, 205, 583, 667, 629, 1133, 413, 287, 959, 539, 791, 401] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W464L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W464Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W464R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W464Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W464Common :
    candidate27Grouped20254Genus1ColumnBasis1W464.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W464Enough :
    candidate27Grouped20254Genus1ColumnBasis1W464.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W464
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W464C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W464L
    candidate27Grouped20254Genus1ColumnBasis1W464R (by decide +kernel)

end Freely290
