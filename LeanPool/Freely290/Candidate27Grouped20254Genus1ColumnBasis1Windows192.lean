/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 192

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 192 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W192 : List ℕ :=
  [freelyPackedNat%[
      0x8400000000000000f880000204003ffc0000000ff,
      0xf8200000000800803ff000000007f88000001001ffc400041f10000002003fff
    ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000900003ff000000027f88000000003ffc400001f10000000007fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000a00003ff000000007f88000000005ffc400003f1000000000bfff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000c00003ff000000207f88000000101ffc400001f10000000203fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000004ff,
        0xf8200000004800003ff000000007f88000000801ffc400001f10000001003fff
      ],
    freelyPackedNat%[
        0x8400000000000001f880000204003ffc0000000ff,
        0xf8200000000800003ff000000047f88000000021ffc400001f10000000043fff
      ],
    freelyPackedNat%[
        0x8400000000000002f880000204003ffc0000000ff,
        0xf8200000000800003ff000002007f88000004001ffc400001f10000008003fff
      ],
    freelyPackedNat%[
        0x8400000000000004f880000204003ffc0000000ff,
        0xf8200000000800003ff000004007f88000010001ffc400001f10000020003fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000000003ff08000000ff82000000011ffc000009f04000000023fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000000007ff080000007f82000000009ffc000005f04000000013fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000000803ff080000007f82000001001ffc000041f04000002003fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000100003ff080000027f82000000003ffc000001f04000000007fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000200003ff080000007f82000000005ffc000003f0400000000bfff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf8080000000400003ff080000207f82000000101ffc000001f04000000203fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000004ff,
        0xf8080000004000003ff080000007f82000000801ffc000001f04000001003fff
      ],
    freelyPackedNat%[
        0x20008000000000000801f820000200003ffc8000000ff,
        0xf8080000000000003ff080000047f82000000021ffc000001f04000000043fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 192 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W192C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8400000000000000f880000204003ffc0000000ff,
      0xf8200000000800803ff000000007f88000001001ffc400041f10000002003fff
    ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000900003ff000000027f88000000003ffc400001f10000000007fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000a00003ff000000007f88000000005ffc400003f1000000000bfff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000c00003ff000000207f88000000101ffc400001f10000000203fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000004ff,
              0xf8200000004800003ff000000007f88000000801ffc400001f10000001003fff
            ],
          freelyPackedNat%[
              0x8400000000000001f880000204003ffc0000000ff,
              0xf8200000000800003ff000000047f88000000021ffc400001f10000000043fff
            ],
          freelyPackedNat%[
              0x8400000000000002f880000204003ffc0000000ff,
              0xf8200000000800003ff000002007f88000004001ffc400001f10000008003fff
            ],
          freelyPackedNat%[
              0x8400000000000004f880000204003ffc0000000ff,
              0xf8200000000800003ff000004007f88000010001ffc400001f10000020003fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000000003ff08000000ff82000000011ffc000009f04000000023fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000000007ff080000007f82000000009ffc000005f04000000013fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000000803ff080000007f82000001001ffc000041f04000002003fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000100003ff080000027f82000000003ffc000001f04000000007fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000200003ff080000007f82000000005ffc000003f0400000000bfff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf8080000000400003ff080000207f82000000101ffc000001f04000000203fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000004ff,
              0xf8080000004000003ff080000007f82000000801ffc000001f04000001003fff
            ],
          freelyPackedNat%[
              0x20008000000000000801f820000200003ffc8000000ff,
              0xf8080000000000003ff080000047f82000000021ffc000001f04000000043fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 192 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W192Code (i : Fin 16) : ℕ :=
  (#[500, 38, 80, 332, 458, 206, 584, 668, 162, 120, 498, 36, 78, 330, 456, 204] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W192L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W192Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W192R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W192Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W192Common :
    candidate27Grouped20254Genus1ColumnBasis1W192.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W192Enough :
    candidate27Grouped20254Genus1ColumnBasis1W192.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W192
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W192C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W192L
    candidate27Grouped20254Genus1ColumnBasis1W192R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 208 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W208 : List ℕ :=
  [freelyPackedNat%[
      0x20008000000000000802f820000200003ffc8000000ff,
      0xf8080000000000003ff080002007f82000004001ffc000001f04000008003fff
    ],
    freelyPackedNat%[
        0x20008000000000000804f820000200003ffc8000000ff,
        0xf8080000000000003ff080004007f82000010001ffc000001f04000020003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200183ffc0000a00ff,
        0xf8000000010000403ff000000807f80000008401ffc0000a1f00000010803fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200103ffc0000880ff,
        0xf8000000011000003ff000000107f80000008081ffc000081f00000010103fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300083ffc0000200ff,
        0xf8000010000000403ff000000807f80008000401ffc002021f00010000803fff
      ],
    freelyPackedNat%[
        0x8000000000000018f800001300003ffc0000080ff,
        0xf8000010001000003ff000000107f80008000081ffc002001f00010000103fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200103ffc0000800ff,
        0xf8000001010002003ff000200007f80000808001ffc000481f00001010003fff
      ],
    freelyPackedNat%[
        0x8000000000000110f800000300003ffc0000000ff,
        0xf8000011000002003ff000200007f80008800001ffc002401f00011000003fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220103ffc0000c00ff,
        0xf8000000018000003ff000001007f8000000a001ffc000081f00000014003fff
      ],
    freelyPackedNat%[
        0x8000000000001010f800000320003ffc0000400ff,
        0xf8000010008000003ff000001007f80008002001ffc002001f00010004003fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000008003ff00000000ff80080000011ffc010009f00100000023fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000008007ff000000007f80080000009ffc010005f00100000013fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000008803ff000000007f80080001001ffc010041f00100002003fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000108003ff000000027f80080000003ffc010001f00100000007fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000208003ff000000007f80080000005ffc010003f0010000000bfff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000408003ff000000207f80080000101ffc010001f00100000203fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 208 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W208C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20008000000000000802f820000200003ffc8000000ff,
      0xf8080000000000003ff080002007f82000004001ffc000001f04000008003fff
    ],
          freelyPackedNat%[
              0x20008000000000000804f820000200003ffc8000000ff,
              0xf8080000000000003ff080004007f82000010001ffc000001f04000020003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200183ffc0000a00ff,
              0xf8000000010000403ff000000807f80000008401ffc0000a1f00000010803fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200103ffc0000880ff,
              0xf8000000011000003ff000000107f80000008081ffc000081f00000010103fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300083ffc0000200ff,
              0xf8000010000000403ff000000807f80008000401ffc002021f00010000803fff
            ],
          freelyPackedNat%[
              0x8000000000000018f800001300003ffc0000080ff,
              0xf8000010001000003ff000000107f80008000081ffc002001f00010000103fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200103ffc0000800ff,
              0xf8000001010002003ff000200007f80000808001ffc000481f00001010003fff
            ],
          freelyPackedNat%[
              0x8000000000000110f800000300003ffc0000000ff,
              0xf8000011000002003ff000200007f80008800001ffc002401f00011000003fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220103ffc0000c00ff,
              0xf8000000018000003ff000001007f8000000a001ffc000081f00000014003fff
            ],
          freelyPackedNat%[
              0x8000000000001010f800000320003ffc0000400ff,
              0xf8000010008000003ff000001007f80008002001ffc002001f00010004003fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000008003ff00000000ff80080000011ffc010009f00100000023fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000008007ff000000007f80080000009ffc010005f00100000013fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000008803ff000000007f80080001001ffc010041f00100002003fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000108003ff000000027f80080000003ffc010001f00100000007fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000208003ff000000007f80080000005ffc010003f0010000000bfff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000408003ff000000207f80080000101ffc010001f00100000203fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 208 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W208Code (i : Fin 16) : ℕ :=
  (#[582, 666, 392, 266, 404, 278, 610, 950, 518, 530, 156, 114, 492, 30, 72, 324] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W208L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W208Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W208R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W208Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W208Common :
    candidate27Grouped20254Genus1ColumnBasis1W208.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W208Enough :
    candidate27Grouped20254Genus1ColumnBasis1W208.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W208
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W208C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W208L
    candidate27Grouped20254Genus1ColumnBasis1W208R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 224 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W224 : List ℕ :=
  [freelyPackedNat%[
      0x8000004000000200f800400200403ffc0080004ff,
      0xf8000000004008003ff000000007f80080000801ffc010001f00100001003fff
    ],
    freelyPackedNat%[
        0x8000004000000201f800400200403ffc0080000ff,
        0xf8000000000008003ff000000047f80080000021ffc010001f00100000043fff
      ],
    freelyPackedNat%[
        0x8000004000000202f800400200403ffc0080000ff,
        0xf8000000000008003ff000002007f80080004001ffc010001f00100008003fff
      ],
    freelyPackedNat%[
        0x8000004000000204f800400200403ffc0080000ff,
        0xf8000000000008003ff000004007f80080010001ffc010001f00100020003fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200103ffc0000810ff,
        0xf8000000090000003ff000020007f80000088001ffc000081f00000110003fff
      ],
    freelyPackedNat%[
        0x8000100000000410f800000300003ffc0000010ff,
        0xf8000010080000003ff000020007f80008080001ffc002001f00010100003fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf800000030000000bff000048007f80000120001ffc000101f00000240003fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300000203ff000040087f80000100041ffc000011f00000200083fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000120ff,
        0xf8000000302000003ff000040407f80000100201ffc000001f00000200403fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf800008000000000bff001008007f80020020001ffc000101f00040040003fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000000203ff001000087f80020000041ffc000011f00040000083fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040100ff,
        0xf8000080002000003ff001000407f80020000201ffc000001f00040000403fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf820000000080000bff000008007f88000020001ffc400101f10000040003fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000800203ff000000087f88000000041ffc400011f10000000083fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000100ff,
        0xf8200000002800003ff000000407f88000000201ffc400001f10000000403fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000000ff,
        0xf808000000000000bff080008007f82000020001ffc000101f04000040003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 224 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W224C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000004000000200f800400200403ffc0080004ff,
      0xf8000000004008003ff000000007f80080000801ffc010001f00100001003fff
    ],
          freelyPackedNat%[
              0x8000004000000201f800400200403ffc0080000ff,
              0xf8000000000008003ff000000047f80080000021ffc010001f00100000043fff
            ],
          freelyPackedNat%[
              0x8000004000000202f800400200403ffc0080000ff,
              0xf8000000000008003ff000002007f80080004001ffc010001f00100008003fff
            ],
          freelyPackedNat%[
              0x8000004000000204f800400200403ffc0080000ff,
              0xf8000000000008003ff000004007f80080010001ffc010001f00100020003fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200103ffc0000810ff,
              0xf8000000090000003ff000020007f80000088001ffc000081f00000110003fff
            ],
          freelyPackedNat%[
              0x8000100000000410f800000300003ffc0000010ff,
              0xf8000010080000003ff000020007f80008080001ffc002001f00010100003fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf800000030000000bff000048007f80000120001ffc000101f00000240003fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300000203ff000040087f80000100041ffc000011f00000200083fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000120ff,
              0xf8000000302000003ff000040407f80000100201ffc000001f00000200403fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf800008000000000bff001008007f80020020001ffc000101f00040040003fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000000203ff001000087f80020000041ffc000011f00040000083fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040100ff,
              0xf8000080002000003ff001000407f80020000201ffc000001f00040000403fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf820000000080000bff000008007f88000020001ffc400101f10000040003fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000800203ff000000087f88000000041ffc400011f10000000083fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000100ff,
              0xf8200000002800003ff000000407f88000000201ffc400001f10000000403fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000000ff,
              0xf808000000000000bff080008007f82000020001ffc000101f04000040003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 224 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W224Code (i : Fin 16) : ℕ :=
  (#[450, 198, 576, 660, 606, 782, 691, 229, 355, 700, 238, 364, 710, 248, 374, 708] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W224L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W224Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W224R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W224Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W224Common :
    candidate27Grouped20254Genus1ColumnBasis1W224.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W224Enough :
    candidate27Grouped20254Genus1ColumnBasis1W224.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W224
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W224C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W224L
    candidate27Grouped20254Genus1ColumnBasis1W224R (by decide +kernel)

end Freely290
