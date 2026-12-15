/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 048

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 48 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W48 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000000ff,
      0xf8000000000000207ff000000087f80000000049ffc000015f00000000093fff
    ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000000080bff000008007f80000021001ffc000141f00000042003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000000a03ff000000087f80000001041ffc000051f00000002083fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000010000bff000008027f80000020003ffc000101f00000040007fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000100203ff0000000a7f80000000043ffc000011f00000000087fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000020000bff000008007f80000020005ffc000103f0000004000bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000200203ff000000087f80000000045ffc000013f0000000008bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000040000bff000008207f80000020101ffc000101f00000040203fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000400203ff000000287f80000000141ffc000011f00000000283fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf800000000400000bff000008007f80000020801ffc000101f00000041003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004000203ff000000087f80000000841ffc000011f00000001083fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002000003ff00000040ff80000000211ffc000009f00000000423fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002000007ff000000407f80000000209ffc000005f00000000413fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002000803ff000000407f80000001201ffc000041f00000002403fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002100003ff000000427f80000000203ffc000001f00000000407fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002200003ff000000407f80000000205ffc000003f0000000040bfff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 48 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W48C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000000ff,
      0xf8000000000000207ff000000087f80000000049ffc000015f00000000093fff
    ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000000080bff000008007f80000021001ffc000141f00000042003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000000a03ff000000087f80000001041ffc000051f00000002083fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000010000bff000008027f80000020003ffc000101f00000040007fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000100203ff0000000a7f80000000043ffc000011f00000000087fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000020000bff000008007f80000020005ffc000103f0000004000bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000200203ff000000087f80000000045ffc000013f0000000008bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000040000bff000008207f80000020101ffc000101f00000040203fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000400203ff000000287f80000000141ffc000011f00000000283fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf800000000400000bff000008007f80000020801ffc000101f00000041003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004000203ff000000087f80000000841ffc000011f00000001083fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002000003ff00000040ff80000000211ffc000009f00000000423fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002000007ff000000407f80000000209ffc000005f00000000413fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002000803ff000000407f80000001201ffc000041f00000002403fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002100003ff000000427f80000000203ffc000001f00000000407fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002200003ff000000407f80000000205ffc000003f0000000040bfff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 48 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W48Code (i : Fin 16) : ℕ :=
  (#[89, 478, 221, 16, 5, 58, 47, 310, 217, 436, 220, 134, 92, 347, 8, 50] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W48L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W48Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W48R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W48Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W48Common :
    candidate27Grouped20254Genus1ColumnBasis1W48.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W48Enough :
    candidate27Grouped20254Genus1ColumnBasis1W48.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W48
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W48C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W48L
    candidate27Grouped20254Genus1ColumnBasis1W48R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 64 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W64 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000100ff,
      0xf8000000002400003ff000000607f80000000301ffc000001f00000000603fff
    ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000104ff,
        0xf8000000006000003ff000000407f80000000a01ffc000001f00000001403fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf800000000000000bff000008047f80000020021ffc000101f00000040043fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000000203ff0000000c7f80000000061ffc000011f000000000c3fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000100ff,
        0xf8000000002000003ff000000447f80000000221ffc000001f00000000443fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf800000000000000bff00000a007f80000024001ffc000101f00000048003fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000000203ff000002087f80000004041ffc000011f00000008083fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000100ff,
        0xf8000000002000003ff000002407f80000004201ffc000001f00000008403fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf800000000000000bff00000c007f80000030001ffc000101f00000060003fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000000203ff000004087f80000010041ffc000011f00000020083fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000100ff,
        0xf8000000002000003ff000004407f80000010201ffc000001f00000020403fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000000020bff000008087f80000020041ffc000111f00000040083fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf800000000200000bff000008407f80000020201ffc000101f00000040403fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000100ff,
        0xf8000000002000203ff000000487f80000000241ffc000011f00000000483fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010000003ff00000000ff80000008011ffc000089f00000010023fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010000007ff000000007f80000008009ffc000085f00000010013fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 64 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W64C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000100ff,
      0xf8000000002400003ff000000607f80000000301ffc000001f00000000603fff
    ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000104ff,
              0xf8000000006000003ff000000407f80000000a01ffc000001f00000001403fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf800000000000000bff000008047f80000020021ffc000101f00000040043fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000000203ff0000000c7f80000000061ffc000011f000000000c3fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000100ff,
              0xf8000000002000003ff000000447f80000000221ffc000001f00000000443fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf800000000000000bff00000a007f80000024001ffc000101f00000048003fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000000203ff000002087f80000004041ffc000011f00000008083fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000100ff,
              0xf8000000002000003ff000002407f80000004201ffc000001f00000008403fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf800000000000000bff00000c007f80000030001ffc000101f00000060003fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000000203ff000004087f80000010041ffc000011f00000020083fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000100ff,
              0xf8000000002000003ff000004407f80000010201ffc000001f00000020403fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000000020bff000008087f80000020041ffc000111f00000040083fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf800000000200000bff000008407f80000020201ffc000101f00000040403fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000100ff,
              0xf8000000002000203ff000000487f80000000241ffc000011f00000000483fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010000003ff00000000ff80000008011ffc000089f00000010023fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010000007ff000000007f80000008009ffc000085f00000010013fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 64 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W64Code (i : Fin 16) : ℕ :=
  (#[302, 346, 184, 173, 176, 562, 223, 349, 646, 225, 351, 226, 352, 218, 140, 98] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W64L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W64Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W64R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W64Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W64Common :
    candidate27Grouped20254Genus1ColumnBasis1W64.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W64Enough :
    candidate27Grouped20254Genus1ColumnBasis1W64.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W64
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W64C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W64L
    candidate27Grouped20254Genus1ColumnBasis1W64R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 80 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W80 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000000f800000200103ffc0000800ff,
      0xf8000000010000803ff000000007f80000009001ffc0000c1f00000012003fff
    ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010100003ff000000027f80000008003ffc000081f00000010007fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010200003ff000000007f80000008005ffc000083f0000001000bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010400003ff000000207f80000008101ffc000081f00000010203fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000804ff,
        0xf8000000014000003ff000000007f80000008801ffc000081f00000011003fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200103ffc0000800ff,
        0xf8000000010000003ff000000047f80000008021ffc000081f00000010043fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200103ffc0000800ff,
        0xf8000000010000003ff000002007f8000000c001ffc000081f00000018003fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200103ffc0000800ff,
        0xf8000000010000003ff000004007f80000018001ffc000081f00000030003fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000000003ff00000000ff80008000011ffc002009f00010000023fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000000007ff000000007f80008000009ffc002005f00010000013fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000000803ff000000007f80008001001ffc002041f00010002003fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000100003ff000000027f80008000003ffc002001f00010000007fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000200003ff000000007f80008000005ffc002003f0001000000bfff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000400003ff000000207f80008000101ffc002001f00010000203fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000004ff,
        0xf8000010004000003ff000000007f80008000801ffc002001f00010001003fff
      ],
    freelyPackedNat%[
        0x8000000000000011f800000300003ffc0000000ff,
        0xf8000010000000003ff000000047f80008000021ffc002001f00010000043fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 80 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W80C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000000f800000200103ffc0000800ff,
      0xf8000000010000803ff000000007f80000009001ffc0000c1f00000012003fff
    ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010100003ff000000027f80000008003ffc000081f00000010007fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010200003ff000000007f80000008005ffc000083f0000001000bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010400003ff000000207f80000008101ffc000081f00000010203fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000804ff,
              0xf8000000014000003ff000000007f80000008801ffc000081f00000011003fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200103ffc0000800ff,
              0xf8000000010000003ff000000047f80000008021ffc000081f00000010043fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200103ffc0000800ff,
              0xf8000000010000003ff000002007f8000000c001ffc000081f00000018003fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200103ffc0000800ff,
              0xf8000000010000003ff000004007f80000018001ffc000081f00000030003fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000000003ff00000000ff80008000011ffc002009f00010000023fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000000007ff000000007f80008000009ffc002005f00010000013fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000000803ff000000007f80008001001ffc002041f00010002003fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000100003ff000000027f80008000003ffc002001f00010000007fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000200003ff000000007f80008000005ffc002003f0001000000bfff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000400003ff000000207f80008000101ffc002001f00010000203fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000004ff,
              0xf8000010004000003ff000000007f80008000801ffc002001f00010001003fff
            ],
          freelyPackedNat%[
              0x8000000000000011f800000300003ffc0000000ff,
              0xf8000010000000003ff000000047f80008000021ffc002001f00010000043fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 80 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W80Code (i : Fin 16) : ℕ :=
  (#[476, 14, 56, 308, 434, 182, 560, 603, 152, 110, 488, 26, 68, 320, 446, 194] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W80L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W80Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W80R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W80Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W80Common :
    candidate27Grouped20254Genus1ColumnBasis1W80.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W80Enough :
    candidate27Grouped20254Genus1ColumnBasis1W80.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W80
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W80C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W80L
    candidate27Grouped20254Genus1ColumnBasis1W80R (by decide +kernel)

end Freely290
