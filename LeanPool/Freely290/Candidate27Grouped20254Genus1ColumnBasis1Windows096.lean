/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 096

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 96 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W96 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000012f800000300003ffc0000000ff,
      0xf8000010000000003ff000002007f80008004001ffc002001f00010008003fff
    ],
    freelyPackedNat%[
        0x8000000000000014f800000300003ffc0000000ff,
        0xf8000010000000003ff000004007f80008010001ffc002001f00010020003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000000403ff00000080ff80000000411ffc000029f00000000823fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000000407ff000000807f80000000409ffc000025f00000000813fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000000c03ff000000807f80000001401ffc000061f00000002803fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000100403ff000000827f80000000403ffc000021f00000000807fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000200403ff000000807f80000000405ffc000023f0000000080bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000200ff,
        0xf8000000000400403ff000000a07f80000000501ffc000021f00000000a03fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200083ffc0000204ff,
        0xf8000000004000403ff000000807f80000000c01ffc000021f00000001803fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf800000001000000bff000008007f80000028001ffc000181f00000050003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000800ff,
        0xf8000000010000203ff000000087f80000008041ffc000091f00000010083fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200103ffc0000900ff,
        0xf8000000012000003ff000000407f80000008201ffc000081f00000010403fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200083ffc0000200ff,
        0xf8000000000000403ff000000847f80000000421ffc000021f00000000843fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200083ffc0000200ff,
        0xf8000000000000403ff000002807f80000004401ffc000021f00000008803fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200083ffc0000200ff,
        0xf8000000000000403ff000004807f80000010401ffc000021f00000020803fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001000003ff00000010ff80000000091ffc000009f00000000123fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 96 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W96C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000012f800000300003ffc0000000ff,
      0xf8000010000000003ff000002007f80008004001ffc002001f00010008003fff
    ],
          freelyPackedNat%[
              0x8000000000000014f800000300003ffc0000000ff,
              0xf8000010000000003ff000004007f80008010001ffc002001f00010020003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000000403ff00000080ff80000000411ffc000029f00000000823fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000000407ff000000807f80000000409ffc000025f00000000813fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000000c03ff000000807f80000001401ffc000061f00000002803fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000100403ff000000827f80000000403ffc000021f00000000807fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000200403ff000000807f80000000405ffc000023f0000000080bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000200ff,
              0xf8000000000400403ff000000a07f80000000501ffc000021f00000000a03fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200083ffc0000204ff,
              0xf8000000004000403ff000000807f80000000c01ffc000021f00000001803fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf800000001000000bff000008007f80000028001ffc000181f00000050003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000800ff,
              0xf8000000010000203ff000000087f80000008041ffc000091f00000010083fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200103ffc0000900ff,
              0xf8000000012000003ff000000407f80000008201ffc000081f00000010403fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200083ffc0000200ff,
              0xf8000000000000403ff000000847f80000000421ffc000021f00000000843fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200083ffc0000200ff,
              0xf8000000000000403ff000002807f80000004401ffc000021f00000008803fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200083ffc0000200ff,
              0xf8000000000000403ff000004807f80000010401ffc000021f00000020803fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001000003ff00000010ff80000000091ffc000009f00000000123fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 96 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W96Code (i : Fin 16) : ℕ :=
  (#[572, 656, 135, 93, 389, 9, 51, 303, 388, 604, 224, 350, 177, 391, 393, 132] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W96L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W96Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W96R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W96Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W96Common :
    candidate27Grouped20254Genus1ColumnBasis1W96.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W96Enough :
    candidate27Grouped20254Genus1ColumnBasis1W96.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W96
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W96C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W96L
    candidate27Grouped20254Genus1ColumnBasis1W96R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 112 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W112 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000008f800001200003ffc0000080ff,
      0xf8000000001000007ff000000107f80000000089ffc000005f00000000113fff
    ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001000803ff000000107f80000001081ffc000041f00000002103fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001100003ff000000127f80000000083ffc000001f00000000107fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001200003ff000000107f80000000085ffc000003f0000000010bfff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000080ff,
        0xf8000000001400003ff000000307f80000000181ffc000001f00000000303fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200003ffc0000084ff,
        0xf8000000005000003ff000000107f80000000881ffc000001f00000001103fff
      ],
    freelyPackedNat%[
        0x8000000000000009f800001200003ffc0000080ff,
        0xf8000000001000003ff000000147f800000000a1ffc000001f00000000143fff
      ],
    freelyPackedNat%[
        0x800000000000000af800001200003ffc0000080ff,
        0xf8000000001000003ff000002107f80000004081ffc000001f00000008103fff
      ],
    freelyPackedNat%[
        0x800000000000000cf800001200003ffc0000080ff,
        0xf8000000001000003ff000004107f80000010081ffc000001f00000020103fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf800001000000000bff000008007f80008020001ffc002101f00010040003fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000000ff,
        0xf8000010000000203ff000000087f80008000041ffc002011f00010000083fff
      ],
    freelyPackedNat%[
        0x8000000000000010f800000300003ffc0000100ff,
        0xf8000010002000003ff000000407f80008000201ffc002001f00010000403fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000002003ff00020000ff80000800011ffc000409f00001000023fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000002007ff000200007f80000800009ffc000405f00001000013fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000002803ff000200007f80000801001ffc000441f00001002003fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000102003ff000200027f80000800003ffc000401f00001000007fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 112 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W112C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000008f800001200003ffc0000080ff,
      0xf8000000001000007ff000000107f80000000089ffc000005f00000000113fff
    ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001000803ff000000107f80000001081ffc000041f00000002103fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001100003ff000000127f80000000083ffc000001f00000000107fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001200003ff000000107f80000000085ffc000003f0000000010bfff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000080ff,
              0xf8000000001400003ff000000307f80000000181ffc000001f00000000303fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200003ffc0000084ff,
              0xf8000000005000003ff000000107f80000000881ffc000001f00000001103fff
            ],
          freelyPackedNat%[
              0x8000000000000009f800001200003ffc0000080ff,
              0xf8000000001000003ff000000147f800000000a1ffc000001f00000000143fff
            ],
          freelyPackedNat%[
              0x800000000000000af800001200003ffc0000080ff,
              0xf8000000001000003ff000002107f80000004081ffc000001f00000008103fff
            ],
          freelyPackedNat%[
              0x800000000000000cf800001200003ffc0000080ff,
              0xf8000000001000003ff000004107f80000010081ffc000001f00000020103fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf800001000000000bff000008007f80008020001ffc002101f00010040003fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000000ff,
              0xf8000010000000203ff000000087f80008000041ffc002011f00010000083fff
            ],
          freelyPackedNat%[
              0x8000000000000010f800000300003ffc0000100ff,
              0xf8000010002000003ff000000407f80008000201ffc002001f00010000403fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000002003ff00020000ff80000800011ffc000409f00001000023fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000002007ff000200007f80000800009ffc000405f00001000013fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000002803ff000200007f80000801001ffc000441f00001002003fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000102003ff000200027f80000800003ffc000401f00001000007fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 112 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W112Code (i : Fin 16) : ℕ :=
  (#[90, 263, 6, 48, 259, 262, 174, 265, 267, 698, 236, 362, 148, 106, 484, 22] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W112L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W112Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W112R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W112Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W112Common :
    candidate27Grouped20254Genus1ColumnBasis1W112.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W112Enough :
    candidate27Grouped20254Genus1ColumnBasis1W112.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W112
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W112C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W112L
    candidate27Grouped20254Genus1ColumnBasis1W112R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 128 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W128 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000100f800000200003ffc0000000ff,
      0xf8000001000202003ff000200007f80000800005ffc000403f0000100000bfff
    ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000000ff,
        0xf8000001000402003ff000200207f80000800101ffc000401f00001000203fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200003ffc0000004ff,
        0xf8000001004002003ff000200007f80000800801ffc000401f00001001003fff
      ],
    freelyPackedNat%[
        0x8000000000000101f800000200003ffc0000000ff,
        0xf8000001000002003ff000200047f80000800021ffc000401f00001000043fff
      ],
    freelyPackedNat%[
        0x8000000000000102f800000200003ffc0000000ff,
        0xf8000001000002003ff000202007f80000804001ffc000401f00001008003fff
      ],
    freelyPackedNat%[
        0x8000000000000104f800000200003ffc0000000ff,
        0xf8000001000002003ff000204007f80000810001ffc000401f00001020003fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008000003ff00000100ff80000002011ffc000009f00000004023fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008000007ff000001007f80000002009ffc000005f00000004013fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008000803ff000001007f80000003001ffc000041f00000006003fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008100003ff000001027f80000002003ffc000001f00000004007fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008200003ff000001007f80000002005ffc000003f0000000400bfff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000400ff,
        0xf8000000008400003ff000001207f80000002101ffc000001f00000004203fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220003ffc0000404ff,
        0xf800000000c000003ff000001007f80000002801ffc000001f00000005003fff
      ],
    freelyPackedNat%[
        0x8000000000001001f800000220003ffc0000400ff,
        0xf8000000008000003ff000001047f80000002021ffc000001f00000004043fff
      ],
    freelyPackedNat%[
        0x8000000000001002f800000220003ffc0000400ff,
        0xf8000000008000003ff000003007f80000006001ffc000001f0000000c003fff
      ],
    freelyPackedNat%[
        0x8000000000001004f800000220003ffc0000400ff,
        0xf8000000008000003ff000005007f80000012001ffc000001f00000024003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 128 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W128C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000100f800000200003ffc0000000ff,
      0xf8000001000202003ff000200007f80000800005ffc000403f0000100000bfff
    ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000000ff,
              0xf8000001000402003ff000200207f80000800101ffc000401f00001000203fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200003ffc0000004ff,
              0xf8000001004002003ff000200007f80000800801ffc000401f00001001003fff
            ],
          freelyPackedNat%[
              0x8000000000000101f800000200003ffc0000000ff,
              0xf8000001000002003ff000200047f80000800021ffc000401f00001000043fff
            ],
          freelyPackedNat%[
              0x8000000000000102f800000200003ffc0000000ff,
              0xf8000001000002003ff000202007f80000804001ffc000401f00001008003fff
            ],
          freelyPackedNat%[
              0x8000000000000104f800000200003ffc0000000ff,
              0xf8000001000002003ff000204007f80000810001ffc000401f00001020003fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008000003ff00000100ff80000002011ffc000009f00000004023fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008000007ff000001007f80000002009ffc000005f00000004013fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008000803ff000001007f80000003001ffc000041f00000006003fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008100003ff000001027f80000002003ffc000001f00000004007fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008200003ff000001007f80000002005ffc000003f0000000400bfff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000400ff,
              0xf8000000008400003ff000001207f80000002101ffc000001f00000004203fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220003ffc0000404ff,
              0xf800000000c000003ff000001007f80000002801ffc000001f00000005003fff
            ],
          freelyPackedNat%[
              0x8000000000001001f800000220003ffc0000400ff,
              0xf8000000008000003ff000001047f80000002021ffc000001f00000004043fff
            ],
          freelyPackedNat%[
              0x8000000000001002f800000220003ffc0000400ff,
              0xf8000000008000003ff000003007f80000006001ffc000001f0000000c003fff
            ],
          freelyPackedNat%[
              0x8000000000001004f800000220003ffc0000400ff,
              0xf8000000008000003ff000005007f80000012001ffc000001f00000024003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 128 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W128Code (i : Fin 16) : ℕ :=
  (#[64, 316, 442, 190, 568, 652, 138, 96, 474, 12, 54, 306, 432, 180, 517, 519] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W128L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W128Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W128R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W128Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W128Common :
    candidate27Grouped20254Genus1ColumnBasis1W128.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W128Enough :
    candidate27Grouped20254Genus1ColumnBasis1W128.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W128
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W128C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W128L
    candidate27Grouped20254Genus1ColumnBasis1W128R (by decide +kernel)

end Freely290
