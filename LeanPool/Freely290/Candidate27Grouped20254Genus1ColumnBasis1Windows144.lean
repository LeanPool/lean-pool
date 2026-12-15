/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 144

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 144 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W144 : List ℕ :=
  [freelyPackedNat%[
      0x8000100000000400f800000200003ffc0000010ff,
      0xf8000000080000003ff00002000ff80000080011ffc000009f00000100023fff
    ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080000007ff000020007f80000080009ffc000005f00000100013fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080000803ff000020007f80000081001ffc000041f00000102003fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080100003ff000020027f80000080003ffc000001f00000100007fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080200003ff000020007f80000080005ffc000003f0000010000bfff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080400003ff000020207f80000080101ffc000001f00000100203fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000014ff,
        0xf8000000084000003ff000020007f80000080801ffc000001f00000101003fff
      ],
    freelyPackedNat%[
        0x8000100000000401f800000200003ffc0000010ff,
        0xf8000000080000003ff000020047f80000080021ffc000001f00000100043fff
      ],
    freelyPackedNat%[
        0x8000100000000402f800000200003ffc0000010ff,
        0xf8000000080000003ff000022007f80000084001ffc000001f00000108003fff
      ],
    freelyPackedNat%[
        0x8000100000000404f800000200003ffc0000010ff,
        0xf8000000080000003ff000024007f80000090001ffc000001f00000120003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf800000000000040bff000008807f80000020401ffc000121f00000040803fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000000603ff000000887f80000000441ffc000031f00000000883fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000300ff,
        0xf8000000002000403ff000000c07f80000000601ffc000021f00000000c03fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf800000000100000bff000008107f80000020081ffc000101f00000040103fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001000203ff000000187f800000000c1ffc000011f00000000183fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000180ff,
        0xf8000000003000003ff000000507f80000000281ffc000001f00000000503fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 144 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W144C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000100000000400f800000200003ffc0000010ff,
      0xf8000000080000003ff00002000ff80000080011ffc000009f00000100023fff
    ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080000007ff000020007f80000080009ffc000005f00000100013fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080000803ff000020007f80000081001ffc000041f00000102003fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080100003ff000020027f80000080003ffc000001f00000100007fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080200003ff000020007f80000080005ffc000003f0000010000bfff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080400003ff000020207f80000080101ffc000001f00000100203fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000014ff,
              0xf8000000084000003ff000020007f80000080801ffc000001f00000101003fff
            ],
          freelyPackedNat%[
              0x8000100000000401f800000200003ffc0000010ff,
              0xf8000000080000003ff000020047f80000080021ffc000001f00000100043fff
            ],
          freelyPackedNat%[
              0x8000100000000402f800000200003ffc0000010ff,
              0xf8000000080000003ff000022007f80000084001ffc000001f00000108003fff
            ],
          freelyPackedNat%[
              0x8000100000000404f800000200003ffc0000010ff,
              0xf8000000080000003ff000024007f80000090001ffc000001f00000120003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf800000000000040bff000008807f80000020401ffc000121f00000040803fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000000603ff000000887f80000000441ffc000031f00000000883fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000300ff,
              0xf8000000002000403ff000000c07f80000000601ffc000021f00000000c03fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf800000000100000bff000008107f80000020081ffc000101f00000040103fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001000203ff000000187f800000000c1ffc000011f00000000183fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000180ff,
              0xf8000000003000003ff000000507f80000000281ffc000001f00000000503fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 144 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W144Code (i : Fin 16) : ℕ :=
  (#[144, 102, 480, 18, 60, 312, 438, 186, 564, 648, 394, 219, 345, 268, 216, 260] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W144L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W144Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W144R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W144Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W144Common :
    candidate27Grouped20254Genus1ColumnBasis1W144.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W144Enough :
    candidate27Grouped20254Genus1ColumnBasis1W144.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W144
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W144C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W144L
    candidate27Grouped20254Genus1ColumnBasis1W144R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 160 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W160 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000010f800000300103ffc0000800ff,
      0xf8000010010000003ff000000007f80008008001ffc002081f00010010003fff
    ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf800000100000200bff000208007f80000820001ffc000501f00001040003fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000002203ff000200087f80000800041ffc000411f00001000083fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000100ff,
        0xf8000001002002003ff000200407f80000800201ffc000401f00001000403fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf800000000800000bff000009007f80000022001ffc000101f00000044003fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008000203ff000001087f80000002041ffc000011f00000004083fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000500ff,
        0xf800000000a000003ff000001407f80000002201ffc000001f00000004403fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf800000008000000bff000028007f800000a0001ffc000101f00000140003fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000010ff,
        0xf8000000080000203ff000020087f80000080041ffc000011f00000100083fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200003ffc0000110ff,
        0xf8000000082000003ff000020407f80000080201ffc000001f00000100403fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300000003ff00004000ff80000100011ffc000009f00000200023fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300000007ff000040007f80000100009ffc000005f00000200013fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300000803ff000040007f80000101001ffc000041f00000202003fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300100003ff000040027f80000100003ffc000001f00000200007fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300200003ff000040007f80000100005ffc000003f0000020000bfff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200003ffc0000020ff,
        0xf8000000300400003ff000040207f80000100101ffc000001f00000200203fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 160 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W160C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000010f800000300103ffc0000800ff,
      0xf8000010010000003ff000000007f80008008001ffc002081f00010010003fff
    ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf800000100000200bff000208007f80000820001ffc000501f00001040003fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000002203ff000200087f80000800041ffc000411f00001000083fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000100ff,
              0xf8000001002002003ff000200407f80000800201ffc000401f00001000403fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf800000000800000bff000009007f80000022001ffc000101f00000044003fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008000203ff000001087f80000002041ffc000011f00000004083fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000500ff,
              0xf800000000a000003ff000001407f80000002201ffc000001f00000004403fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf800000008000000bff000028007f800000a0001ffc000101f00000140003fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000010ff,
              0xf8000000080000203ff000020087f80000080041ffc000011f00000100083fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200003ffc0000110ff,
              0xf8000000082000003ff000020407f80000080201ffc000001f00000100403fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300000003ff00004000ff80000100011ffc000009f00000200023fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300000007ff000040007f80000100009ffc000005f00000200013fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300000803ff000040007f80000101001ffc000041f00000202003fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300100003ff000040027f80000100003ffc000001f00000200007fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300200003ff000040007f80000100005ffc000003f0000020000bfff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200003ffc0000020ff,
              0xf8000000300400003ff000040207f80000100101ffc000001f00000200203fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 160 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W160Code (i : Fin 16) : ℕ :=
  (#[614, 694, 232, 358, 520, 222, 348, 690, 228, 354, 145, 103, 481, 19, 61, 313] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W160L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W160Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W160R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W160Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W160Common :
    candidate27Grouped20254Genus1ColumnBasis1W160.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W160Enough :
    candidate27Grouped20254Genus1ColumnBasis1W160.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W160
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W160C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W160L
    candidate27Grouped20254Genus1ColumnBasis1W160R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 176 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W176 : List ℕ :=
  [freelyPackedNat%[
      0x8000200000010000f800000200003ffc0000024ff,
      0xf8000000304000003ff000040007f80000100801ffc000001f00000201003fff
    ],
    freelyPackedNat%[
        0x8000200000010001f800000200003ffc0000020ff,
        0xf8000000300000003ff000040047f80000100021ffc000001f00000200043fff
      ],
    freelyPackedNat%[
        0x8000200000010002f800000200003ffc0000020ff,
        0xf8000000300000003ff000042007f80000104001ffc000001f00000208003fff
      ],
    freelyPackedNat%[
        0x8000200000010004f800000200003ffc0000020ff,
        0xf8000000300000003ff000044007f80000110001ffc000001f00000220003fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000000003ff00100000ff80020000011ffc000009f00040000023fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000000007ff001000007f80020000009ffc000005f00040000013fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000000803ff001000007f80020001001ffc000041f00040002003fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000100003ff001000027f80020000003ffc000001f00040000007fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000200003ff001000007f80020000005ffc000003f0004000000bfff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040000ff,
        0xf8000080000400003ff001000207f80020000101ffc000001f00040000203fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200003ffc0040004ff,
        0xf8000080004000003ff001000007f80020000801ffc000001f00040001003fff
      ],
    freelyPackedNat%[
        0x8006000000000001f800100200003ffc0040000ff,
        0xf8000080000000003ff001000047f80020000021ffc000001f00040000043fff
      ],
    freelyPackedNat%[
        0x8006000000000002f800100200003ffc0040000ff,
        0xf8000080000000003ff001002007f80020004001ffc000001f00040008003fff
      ],
    freelyPackedNat%[
        0x8006000000000004f800100200003ffc0040000ff,
        0xf8000080000000003ff001004007f80020010001ffc000001f00040020003fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000800003ff00000000ff88000000011ffc400009f10000000023fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204003ffc0000000ff,
        0xf8200000000800007ff000000007f88000000009ffc400005f10000000013fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 176 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W176C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000200000010000f800000200003ffc0000024ff,
      0xf8000000304000003ff000040007f80000100801ffc000001f00000201003fff
    ],
          freelyPackedNat%[
              0x8000200000010001f800000200003ffc0000020ff,
              0xf8000000300000003ff000040047f80000100021ffc000001f00000200043fff
            ],
          freelyPackedNat%[
              0x8000200000010002f800000200003ffc0000020ff,
              0xf8000000300000003ff000042007f80000104001ffc000001f00000208003fff
            ],
          freelyPackedNat%[
              0x8000200000010004f800000200003ffc0000020ff,
              0xf8000000300000003ff000044007f80000110001ffc000001f00000220003fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000000003ff00100000ff80020000011ffc000009f00040000023fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000000007ff001000007f80020000009ffc000005f00040000013fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000000803ff001000007f80020001001ffc000041f00040002003fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000100003ff001000027f80020000003ffc000001f00040000007fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000200003ff001000007f80020000005ffc000003f0004000000bfff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040000ff,
              0xf8000080000400003ff001000207f80020000101ffc000001f00040000203fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200003ffc0040004ff,
              0xf8000080004000003ff001000007f80020000801ffc000001f00040001003fff
            ],
          freelyPackedNat%[
              0x8006000000000001f800100200003ffc0040000ff,
              0xf8000080000000003ff001000047f80020000021ffc000001f00040000043fff
            ],
          freelyPackedNat%[
              0x8006000000000002f800100200003ffc0040000ff,
              0xf8000080000000003ff001002007f80020004001ffc000001f00040008003fff
            ],
          freelyPackedNat%[
              0x8006000000000004f800100200003ffc0040000ff,
              0xf8000080000000003ff001004007f80020010001ffc000001f00040020003fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000800003ff00000000ff88000000011ffc400009f10000000023fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204003ffc0000000ff,
              0xf8200000000800007ff000000007f88000000009ffc400005f10000000013fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 176 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W176Code (i : Fin 16) : ℕ :=
  (#[439, 187, 565, 649, 154, 112, 490, 28, 70, 322, 448, 196, 574, 658, 164, 122] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W176L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W176Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W176R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W176Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W176Common :
    candidate27Grouped20254Genus1ColumnBasis1W176.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W176Enough :
    candidate27Grouped20254Genus1ColumnBasis1W176.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W176
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W176C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W176L
    candidate27Grouped20254Genus1ColumnBasis1W176R (by decide +kernel)

end Freely290
