/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 336

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 336 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W336 : List ℕ :=
  [freelyPackedNat%[
      0x80048000c00004000000f800018200003ffc0000000ff,
      0xf8000002000400003ff000000207f80001000101ffc000801f00002000203fff
    ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000004ff,
        0xf8000002004000003ff000000007f80001000801ffc000801f00002001003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000001f800018200003ffc0000000ff,
        0xf8000002000000003ff000000047f80001000021ffc000801f00002000043fff
      ],
    freelyPackedNat%[
        0x80048000c00004000002f800018200003ffc0000000ff,
        0xf8000002000000003ff000002007f80001004001ffc000801f00002008003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000004f800018200003ffc0000000ff,
        0xf8000002000000003ff000004007f80001010001ffc000801f00002020003fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf840000000008000bff200008007f90000020001ffc800101f20000040003fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000080203ff200000087f90000000041ffc800011f20000000083fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000100ff,
        0xf8400000002080003ff200000407f90000000201ffc800001f20000000403fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200103ffc0004800ff,
        0xf8000000410000003ff000080007f80000208001ffc000081f00000410003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100010f800002300003ffc0004000ff,
        0xf8000010400000003ff000080007f80008200001ffc002001f00010400003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280103ffc0010800ff,
        0xf8000004010000003ff000000007f80002008001ffc000081f00004010003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000010f800000380003ffc0010000ff,
        0xf8000014000000003ff000000007f8000a000001ffc002001f00014000003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000040003ff02000000ff80800000011ffc100009f01000000023fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000040007ff020000007f80800000009ffc100005f01000000013fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000040803ff020000007f80800001001ffc100041f01000002003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000140003ff020000027f80800000003ffc100001f01000000007fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 336 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W336C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x80048000c00004000000f800018200003ffc0000000ff,
      0xf8000002000400003ff000000207f80001000101ffc000801f00002000203fff
    ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000004ff,
              0xf8000002004000003ff000000007f80001000801ffc000801f00002001003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000001f800018200003ffc0000000ff,
              0xf8000002000000003ff000000047f80001000021ffc000801f00002000043fff
            ],
          freelyPackedNat%[
              0x80048000c00004000002f800018200003ffc0000000ff,
              0xf8000002000000003ff000002007f80001004001ffc000801f00002008003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000004f800018200003ffc0000000ff,
              0xf8000002000000003ff000004007f80001010001ffc000801f00002020003fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf840000000008000bff200008007f90000020001ffc800101f20000040003fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000080203ff200000087f90000000041ffc800011f20000000083fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000100ff,
              0xf8400000002080003ff200000407f90000000201ffc800001f20000000403fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200103ffc0004800ff,
              0xf8000000410000003ff000080007f80000208001ffc000081f00000410003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100010f800002300003ffc0004000ff,
              0xf8000010400000003ff000080007f80008200001ffc002001f00010400003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280103ffc0010800ff,
              0xf8000004010000003ff000000007f80002008001ffc000081f00004010003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000010f800000380003ffc0010000ff,
              0xf8000014000000003ff000000007f8000a000001ffc002001f00014000003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000040003ff02000000ff80800000011ffc100009f01000000023fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000040007ff020000007f80800000009ffc100005f01000000013fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000040803ff020000007f80800001001ffc100041f01000002003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000140003ff020000027f80800000003ffc100001f01000000007fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 336 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W336Code (i : Fin 16) : ℕ :=
  (#[317, 443, 191, 569, 653, 711, 249, 375, 608, 866, 612, 1034, 160, 118, 496, 34] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W336L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W336Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W336R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W336Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W336Common :
    candidate27Grouped20254Genus1ColumnBasis1W336.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W336Enough :
    candidate27Grouped20254Genus1ColumnBasis1W336.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W336
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W336C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W336L
    candidate27Grouped20254Genus1ColumnBasis1W336R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 352 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W352 : List ℕ :=
  [freelyPackedNat%[
      0x20000108080040000000000f800000600003ffc0000000ff,
      0xf8010000000240003ff020000007f80800000005ffc100003f0100000000bfff
    ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000440003ff020000207f80800000101ffc100001f01000000203fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000004ff,
        0xf8010000004040003ff020000007f80800000801ffc100001f01000001003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000001f800000600003ffc0000000ff,
        0xf8010000000040003ff020000047f80800000021ffc100001f01000000043fff
      ],
    freelyPackedNat%[
        0x20000108080040000000002f800000600003ffc0000000ff,
        0xf8010000000040003ff020002007f80800004001ffc100001f01000008003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000004f800000600003ffc0000000ff,
        0xf8010000000040003ff020004007f80800010001ffc100001f01000020003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000000103ff80000000ffc0000000011ffe000009f80000000023fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000000107ff800000007fc0000000009ffe000005f80000000013fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000000903ff800000007fc0000001001ffe000041f80000002003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000100103ff800000027fc0000000003ffe000001f80000000007fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000200103ff800000007fc0000000005ffe000003f8000000000bfff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000400103ff800000207fc0000000101ffe000001f80000000203fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000004ff,
        0xfc000000004000103ff800000007fc0000000801ffe000001f80000001003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000001fc00000200043ffc0000000ff,
        0xfc000000000000103ff800000047fc0000000021ffe000001f80000000043fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000002fc00000200043ffc0000000ff,
        0xfc000000000000103ff800002007fc0000004001ffe000001f80000008003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000004fc00000200043ffc0000000ff,
        0xfc000000000000103ff800004007fc0000010001ffe000001f80000020003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 352 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W352C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20000108080040000000000f800000600003ffc0000000ff,
      0xf8010000000240003ff020000007f80800000005ffc100003f0100000000bfff
    ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000440003ff020000207f80800000101ffc100001f01000000203fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000004ff,
              0xf8010000004040003ff020000007f80800000801ffc100001f01000001003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000001f800000600003ffc0000000ff,
              0xf8010000000040003ff020000047f80800000021ffc100001f01000000043fff
            ],
          freelyPackedNat%[
              0x20000108080040000000002f800000600003ffc0000000ff,
              0xf8010000000040003ff020002007f80800004001ffc100001f01000008003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000004f800000600003ffc0000000ff,
              0xf8010000000040003ff020004007f80800010001ffc100001f01000020003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000000103ff80000000ffc0000000011ffe000009f80000000023fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000000107ff800000007fc0000000009ffe000005f80000000013fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000000903ff800000007fc0000001001ffe000041f80000002003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000100103ff800000027fc0000000003ffe000001f80000000007fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000200103ff800000007fc0000000005ffe000003f8000000000bfff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000400103ff800000207fc0000000101ffe000001f80000000203fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000004ff,
              0xfc000000004000103ff800000007fc0000000801ffe000001f80000001003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000001fc00000200043ffc0000000ff,
              0xfc000000000000103ff800000047fc0000000021ffe000001f80000000043fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000002fc00000200043ffc0000000ff,
              0xfc000000000000103ff800002007fc0000004001ffe000001f80000008003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000004fc00000200043ffc0000000ff,
              0xfc000000000000103ff800004007fc0000010001ffe000001f80000020003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 352 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W352Code (i : Fin 16) : ℕ :=
  (#[76, 328, 454, 202, 580, 664, 167, 125, 503, 41, 83, 335, 461, 209, 587, 671] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W352L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W352Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W352R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W352Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W352Common :
    candidate27Grouped20254Genus1ColumnBasis1W352.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W352Enough :
    candidate27Grouped20254Genus1ColumnBasis1W352.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W352
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W352C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W352L
    candidate27Grouped20254Genus1ColumnBasis1W352R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 368 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W368 : List ℕ :=
  [freelyPackedNat%[
      0x8000004000000200f800400200483ffc0080200ff,
      0xf8000000000008403ff000000807f80080000401ffc010021f00100000803fff
    ],
    freelyPackedNat%[
        0x8000004000000208f800401200403ffc0080080ff,
        0xf8000000001008003ff000000107f80080000081ffc010001f00100000103fff
      ],
    freelyPackedNat%[
        0x8000004000000300f800400200403ffc0080000ff,
        0xf800000100000a003ff000200007f80080800001ffc010401f00101000003fff
      ],
    freelyPackedNat%[
        0x8000004000001200f800400220403ffc0080400ff,
        0xf8000000008008003ff000001007f80080002001ffc010001f00100004003fff
      ],
    freelyPackedNat%[
        0x8000104000000600f800400200403ffc0080010ff,
        0xf8000000080008003ff000020007f80080080001ffc010001f00100100003fff
      ],
    freelyPackedNat%[
        0x8006200000010000f800100200003ffc0040020ff,
        0xf8000080300000003ff001040007f80020100001ffc000001f00040200003fff
      ],
    freelyPackedNat%[
        0x8400200000010000f880000204003ffc0000020ff,
        0xf8200000300800003ff000040007f88000100001ffc400001f10000200003fff
      ],
    freelyPackedNat%[
        0x8406000000000000f880100204003ffc0040000ff,
        0xf8200080000800003ff001000007f88020000001ffc400001f10040000003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf806000000000000bff040008007f81000020001ffc000101f02000040003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000002ff,
        0xf8060000000000203ff040000087f81000000041ffc000011f02000000083fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202003ffc4000102ff,
        0xf8060000002000003ff040000407f81000000201ffc000001f02000000403fff
      ],
    freelyPackedNat%[
        0x20008000200000010800f820000200003ffc8000020ff,
        0xf8080000300000003ff080040007f82000100001ffc000001f04000200003fff
      ],
    freelyPackedNat%[
        0x20008006000000000800f820100200003ffc8040000ff,
        0xf8080080000000003ff081000007f82020000001ffc000001f04040000003fff
      ],
    freelyPackedNat%[
        0x20008400000000000800f8a0000204003ffc8000000ff,
        0xf8280000000800003ff080000007f8a000000001ffc400001f14000000003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf800000200000000bff000008007f80001020001ffc000901f00002040003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200003ffc0000000ff,
        0xf8000002000000203ff000000087f80001000041ffc000811f00002000083fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 368 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W368C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000004000000200f800400200483ffc0080200ff,
      0xf8000000000008403ff000000807f80080000401ffc010021f00100000803fff
    ],
          freelyPackedNat%[
              0x8000004000000208f800401200403ffc0080080ff,
              0xf8000000001008003ff000000107f80080000081ffc010001f00100000103fff
            ],
          freelyPackedNat%[
              0x8000004000000300f800400200403ffc0080000ff,
              0xf800000100000a003ff000200007f80080800001ffc010401f00101000003fff
            ],
          freelyPackedNat%[
              0x8000004000001200f800400220403ffc0080400ff,
              0xf8000000008008003ff000001007f80080002001ffc010001f00100004003fff
            ],
          freelyPackedNat%[
              0x8000104000000600f800400200403ffc0080010ff,
              0xf8000000080008003ff000020007f80080080001ffc010001f00100100003fff
            ],
          freelyPackedNat%[
              0x8006200000010000f800100200003ffc0040020ff,
              0xf8000080300000003ff001040007f80020100001ffc000001f00040200003fff
            ],
          freelyPackedNat%[
              0x8400200000010000f880000204003ffc0000020ff,
              0xf8200000300800003ff000040007f88000100001ffc400001f10000200003fff
            ],
          freelyPackedNat%[
              0x8406000000000000f880100204003ffc0040000ff,
              0xf8200080000800003ff001000007f88020000001ffc400001f10040000003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf806000000000000bff040008007f81000020001ffc000101f02000040003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000002ff,
              0xf8060000000000203ff040000087f81000000041ffc000011f02000000083fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202003ffc4000102ff,
              0xf8060000002000003ff040000407f81000000201ffc000001f02000000403fff
            ],
          freelyPackedNat%[
              0x20008000200000010800f820000200003ffc8000020ff,
              0xf8080000300000003ff080040007f82000100001ffc000001f04000200003fff
            ],
          freelyPackedNat%[
              0x20008006000000000800f820100200003ffc8040000ff,
              0xf8080080000000003ff081000007f82020000001ffc000001f04040000003fff
            ],
          freelyPackedNat%[
              0x20008400000000000800f8a0000204003ffc8000000ff,
              0xf8280000000800003ff080000007f8a000000001ffc400001f14000000003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf800000200000000bff000008007f80001020001ffc000901f00002040003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200003ffc0000000ff,
              0xf8000002000000203ff000000087f80001000041ffc000811f00002000083fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 368 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W368Code (i : Fin 16) : ℕ :=
  (#[408, 282, 954, 534, 786, 826, 836, 1214, 707, 245, 371, 834, 1212, 1550, 695, 233] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W368L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W368Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W368R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W368Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W368Common :
    candidate27Grouped20254Genus1ColumnBasis1W368.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W368Enough :
    candidate27Grouped20254Genus1ColumnBasis1W368.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W368
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W368C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W368L
    candidate27Grouped20254Genus1ColumnBasis1W368R (by decide +kernel)

end Freely290
