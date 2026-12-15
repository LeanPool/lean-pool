/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 288

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 288 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W288 : List ℕ :=
  [freelyPackedNat%[
      0x400008800000000008000f800000208003ffc0000000ff,
      0xf8400000000480003ff200000207f90000000101ffc800001f20000000203fff
    ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000004ff,
        0xf8400000004080003ff200000007f90000000801ffc800001f20000001003fff
      ],
    freelyPackedNat%[
        0x400008800000000008001f800000208003ffc0000000ff,
        0xf8400000000080003ff200000047f90000000021ffc800001f20000000043fff
      ],
    freelyPackedNat%[
        0x400008800000000008002f800000208003ffc0000000ff,
        0xf8400000000080003ff200002007f90000004001ffc800001f20000008003fff
      ],
    freelyPackedNat%[
        0x400008800000000008004f800000208003ffc0000000ff,
        0xf8400000000080003ff200004007f90000010001ffc800001f20000020003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf800000040000000bff000088007f80000220001ffc000101f00000440003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400000203ff000080087f80000200041ffc000011f00000400083fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004100ff,
        0xf8000000402000003ff000080407f80000200201ffc000001f00000400403fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf800000400000000bff000008007f80002020001ffc000101f00004040003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000000203ff000000087f80002000041ffc000011f00004000083fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010100ff,
        0xf8000004002000003ff000000407f80002000201ffc000001f00004000403fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200503ffc0080800ff,
        0xf8000000010008003ff000000007f80080008001ffc010081f00100010003fff
      ],
    freelyPackedNat%[
        0x8000004000000210f800400300403ffc0080000ff,
        0xf8000010000008003ff000000007f80088000001ffc012001f00110000003fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200083ffc0000220ff,
        0xf8000000300000403ff000040807f80000100401ffc000021f00000200803fff
      ],
    freelyPackedNat%[
        0x8000200000010008f800001200003ffc00000a0ff,
        0xf8000000301000003ff000040107f80000100081ffc000001f00000200103fff
      ],
    freelyPackedNat%[
        0x8000200000010100f800000200003ffc0000020ff,
        0xf8000001300002003ff000240007f80000900001ffc000401f00001200003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 288 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W288C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x400008800000000008000f800000208003ffc0000000ff,
      0xf8400000000480003ff200000207f90000000101ffc800001f20000000203fff
    ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000004ff,
              0xf8400000004080003ff200000007f90000000801ffc800001f20000001003fff
            ],
          freelyPackedNat%[
              0x400008800000000008001f800000208003ffc0000000ff,
              0xf8400000000080003ff200000047f90000000021ffc800001f20000000043fff
            ],
          freelyPackedNat%[
              0x400008800000000008002f800000208003ffc0000000ff,
              0xf8400000000080003ff200002007f90000004001ffc800001f20000008003fff
            ],
          freelyPackedNat%[
              0x400008800000000008004f800000208003ffc0000000ff,
              0xf8400000000080003ff200004007f90000010001ffc800001f20000020003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf800000040000000bff000088007f80000220001ffc000101f00000440003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400000203ff000080087f80000200041ffc000011f00000400083fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004100ff,
              0xf8000000402000003ff000080407f80000200201ffc000001f00000400403fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf800000400000000bff000008007f80002020001ffc000101f00004040003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000000203ff000000087f80002000041ffc000011f00004000083fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010100ff,
              0xf8000004002000003ff000000407f80002000201ffc000001f00004000403fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200503ffc0080800ff,
              0xf8000000010008003ff000000007f80080008001ffc010081f00100010003fff
            ],
          freelyPackedNat%[
              0x8000004000000210f800400300403ffc0080000ff,
              0xf8000010000008003ff000000007f80088000001ffc012001f00110000003fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200083ffc0000220ff,
              0xf8000000300000403ff000040807f80000100401ffc000021f00000200803fff
            ],
          freelyPackedNat%[
              0x8000200000010008f800001200003ffc00000a0ff,
              0xf8000000301000003ff000040107f80000100081ffc000001f00000200103fff
            ],
          freelyPackedNat%[
              0x8000200000010100f800000200003ffc0000020ff,
              0xf8000001300002003ff000240007f80000900001ffc000401f00001200003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 288 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W288Code (i : Fin 16) : ℕ :=
  (#[333, 459, 207, 585, 669, 692, 230, 356, 696, 234, 360, 618, 1122, 397, 271, 820] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W288L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W288Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W288R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W288Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W288Common :
    candidate27Grouped20254Genus1ColumnBasis1W288.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W288Enough :
    candidate27Grouped20254Genus1ColumnBasis1W288.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W288
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W288C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W288L
    candidate27Grouped20254Genus1ColumnBasis1W288R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 304 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W304 : List ℕ :=
  [freelyPackedNat%[
      0x8000200000011000f800000220003ffc0000420ff,
      0xf8000000308000003ff000041007f80000102001ffc000001f00000204003fff
    ],
    freelyPackedNat%[
        0x8000300000010400f800000200003ffc0000030ff,
        0xf8000000380000003ff000060007f80000180001ffc000001f00000300003fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200083ffc0040200ff,
        0xf8000080000000403ff001000807f80020000401ffc000021f00040000803fff
      ],
    freelyPackedNat%[
        0x8006000000000008f800101200003ffc0040080ff,
        0xf8000080001000003ff001000107f80020000081ffc000001f00040000103fff
      ],
    freelyPackedNat%[
        0x8006000000000100f800100200003ffc0040000ff,
        0xf8000081000002003ff001200007f80020800001ffc000401f00041000003fff
      ],
    freelyPackedNat%[
        0x8006000000001000f800100220003ffc0040400ff,
        0xf8000080008000003ff001001007f80020002001ffc000001f00040004003fff
      ],
    freelyPackedNat%[
        0x8006100000000400f800100200003ffc0040010ff,
        0xf8000080080000003ff001020007f80020080001ffc000001f00040100003fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204083ffc0000200ff,
        0xf8200000000800403ff000000807f88000000401ffc400021f10000000803fff
      ],
    freelyPackedNat%[
        0x8400000000000008f880001204003ffc0000080ff,
        0xf8200000001800003ff000000107f88000000081ffc400001f10000000103fff
      ],
    freelyPackedNat%[
        0x8400000000000100f880000204003ffc0000000ff,
        0xf8200001000802003ff000200007f88000800001ffc400401f10001000003fff
      ],
    freelyPackedNat%[
        0x8400000000001000f880000224003ffc0000400ff,
        0xf8200000008800003ff000001007f88000002001ffc400001f10000004003fff
      ],
    freelyPackedNat%[
        0x8400100000000400f880000204003ffc0000010ff,
        0xf8200000080800003ff000020007f88000080001ffc400001f10000100003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000000003ff04000000ff81000000011ffc000009f02000000023fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000000007ff040000007f81000000009ffc000005f02000000013fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000000803ff040000007f81000001001ffc000041f02000002003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000100003ff040000027f81000000003ffc000001f02000000007fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 304 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W304C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000200000011000f800000220003ffc0000420ff,
      0xf8000000308000003ff000041007f80000102001ffc000001f00000204003fff
    ],
          freelyPackedNat%[
              0x8000300000010400f800000200003ffc0000030ff,
              0xf8000000380000003ff000060007f80000180001ffc000001f00000300003fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200083ffc0040200ff,
              0xf8000080000000403ff001000807f80020000401ffc000021f00040000803fff
            ],
          freelyPackedNat%[
              0x8006000000000008f800101200003ffc0040080ff,
              0xf8000080001000003ff001000107f80020000081ffc000001f00040000103fff
            ],
          freelyPackedNat%[
              0x8006000000000100f800100200003ffc0040000ff,
              0xf8000081000002003ff001200007f80020800001ffc000401f00041000003fff
            ],
          freelyPackedNat%[
              0x8006000000001000f800100220003ffc0040400ff,
              0xf8000080008000003ff001001007f80020002001ffc000001f00040004003fff
            ],
          freelyPackedNat%[
              0x8006100000000400f800100200003ffc0040010ff,
              0xf8000080080000003ff001020007f80020080001ffc000001f00040100003fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204083ffc0000200ff,
              0xf8200000000800403ff000000807f88000000401ffc400021f10000000803fff
            ],
          freelyPackedNat%[
              0x8400000000000008f880001204003ffc0000080ff,
              0xf8200000001800003ff000000107f88000000081ffc400001f10000000103fff
            ],
          freelyPackedNat%[
              0x8400000000000100f880000204003ffc0000000ff,
              0xf8200001000802003ff000200007f88000800001ffc400401f10001000003fff
            ],
          freelyPackedNat%[
              0x8400000000001000f880000224003ffc0000400ff,
              0xf8200000008800003ff000001007f88000002001ffc400001f10000004003fff
            ],
          freelyPackedNat%[
              0x8400100000000400f880000204003ffc0000010ff,
              0xf8200000080800003ff000020007f88000080001ffc400001f10000100003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000000003ff04000000ff81000000011ffc000009f02000000023fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000000007ff040000007f81000000009ffc000005f02000000013fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000000803ff040000007f81000001001ffc000041f02000002003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000100003ff040000027f81000000003ffc000001f02000000007fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 304 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W304Code (i : Fin 16) : ℕ :=
  (#[523, 775, 406, 280, 952, 532, 784, 416, 290, 962, 542, 794, 161, 119, 497, 35] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W304L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W304Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W304R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W304Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W304Common :
    candidate27Grouped20254Genus1ColumnBasis1W304.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W304Enough :
    candidate27Grouped20254Genus1ColumnBasis1W304.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W304
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W304C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W304L
    candidate27Grouped20254Genus1ColumnBasis1W304R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 320 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W320 : List ℕ :=
  [freelyPackedNat%[
      0x10008100000000000000f810000202003ffc4000002ff,
      0xf8060000000200003ff040000007f81000000005ffc000003f0200000000bfff
    ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000400003ff040000207f81000000101ffc000001f02000000203fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000006ff,
        0xf8060000004000003ff040000007f81000000801ffc000001f02000001003fff
      ],
    freelyPackedNat%[
        0x10008100000000000001f810000202003ffc4000002ff,
        0xf8060000000000003ff040000047f81000000021ffc000001f02000000043fff
      ],
    freelyPackedNat%[
        0x10008100000000000002f810000202003ffc4000002ff,
        0xf8060000000000003ff040002007f81000004001ffc000001f02000008003fff
      ],
    freelyPackedNat%[
        0x10008100000000000004f810000202003ffc4000002ff,
        0xf8060000000000003ff040004007f81000010001ffc000001f02000020003fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200083ffc8000200ff,
        0xf8080000000000403ff080000807f82000000401ffc000021f04000000803fff
      ],
    freelyPackedNat%[
        0x20008000000000000808f820001200003ffc8000080ff,
        0xf8080000001000003ff080000107f82000000081ffc000001f04000000103fff
      ],
    freelyPackedNat%[
        0x20008000000000000900f820000200003ffc8000000ff,
        0xf8080001000002003ff080200007f82000800001ffc000401f04001000003fff
      ],
    freelyPackedNat%[
        0x20008000000000001800f820000220003ffc8000400ff,
        0xf8080000008000003ff080001007f82000002001ffc000001f04000004003fff
      ],
    freelyPackedNat%[
        0x20008000100000000c00f820000200003ffc8000010ff,
        0xf8080000080000003ff080020007f82000080001ffc000001f04000100003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000000003ff00000000ff80001000011ffc000809f00002000023fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000000007ff000000007f80001000009ffc000805f00002000013fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000000803ff000000007f80001001001ffc000841f00002002003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000100003ff000000027f80001000003ffc000801f00002000007fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000200003ff000000007f80001000005ffc000803f0000200000bfff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 320 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W320C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x10008100000000000000f810000202003ffc4000002ff,
      0xf8060000000200003ff040000007f81000000005ffc000003f0200000000bfff
    ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000400003ff040000207f81000000101ffc000001f02000000203fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000006ff,
              0xf8060000004000003ff040000007f81000000801ffc000001f02000001003fff
            ],
          freelyPackedNat%[
              0x10008100000000000001f810000202003ffc4000002ff,
              0xf8060000000000003ff040000047f81000000021ffc000001f02000000043fff
            ],
          freelyPackedNat%[
              0x10008100000000000002f810000202003ffc4000002ff,
              0xf8060000000000003ff040002007f81000004001ffc000001f02000008003fff
            ],
          freelyPackedNat%[
              0x10008100000000000004f810000202003ffc4000002ff,
              0xf8060000000000003ff040004007f81000010001ffc000001f02000020003fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200083ffc8000200ff,
              0xf8080000000000403ff080000807f82000000401ffc000021f04000000803fff
            ],
          freelyPackedNat%[
              0x20008000000000000808f820001200003ffc8000080ff,
              0xf8080000001000003ff080000107f82000000081ffc000001f04000000103fff
            ],
          freelyPackedNat%[
              0x20008000000000000900f820000200003ffc8000000ff,
              0xf8080001000002003ff080200007f82000800001ffc000401f04001000003fff
            ],
          freelyPackedNat%[
              0x20008000000000001800f820000220003ffc8000400ff,
              0xf8080000008000003ff080001007f82000002001ffc000001f04000004003fff
            ],
          freelyPackedNat%[
              0x20008000100000000c00f820000200003ffc8000010ff,
              0xf8080000080000003ff080020007f82000080001ffc000001f04000100003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000000003ff00000000ff80001000011ffc000809f00002000023fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000000007ff000000007f80001000009ffc000805f00002000013fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000000803ff000000007f80001001001ffc000841f00002002003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000100003ff000000027f80001000003ffc000801f00002000007fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000200003ff000000007f80001000005ffc000803f0000200000bfff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 320 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W320Code (i : Fin 16) : ℕ :=
  (#[77, 329, 455, 203, 581, 665, 414, 288, 960, 540, 792, 149, 107, 485, 23, 65] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W320L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W320Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W320R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W320Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W320Common :
    candidate27Grouped20254Genus1ColumnBasis1W320.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W320Enough :
    candidate27Grouped20254Genus1ColumnBasis1W320.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W320
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W320C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W320L
    candidate27Grouped20254Genus1ColumnBasis1W320R (by decide +kernel)

end Freely290
