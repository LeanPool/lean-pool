/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 000

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 0 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W0 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000000ff,
      0xf8000000000000007ff00000000ff80000000019ffc00000df00000000033fff
    ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000000803ff00000000ff80000001011ffc000049f00000002023fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000000807ff000000007f80000001009ffc000045f00000002013fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000100003ff00000002ff80000000013ffc000009f00000000027fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000100007ff000000027f8000000000bffc000005f00000000017fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000100803ff000000027f80000001003ffc000041f00000002007fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000200003ff00000000ff80000000015ffc00000bf0000000002bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000200007ff000000007f8000000000dffc000007f0000000001bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000200803ff000000007f80000001005ffc000043f0000000200bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000300003ff000000027f80000000007ffc000003f0000000000ffff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000400003ff00000020ff80000000111ffc000009f00000000223fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000400007ff000000207f80000000109ffc000005f00000000213fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000400803ff000000207f80000001101ffc000041f00000002203fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000500003ff000000227f80000000103ffc000001f00000000207fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000600003ff000000207f80000000105ffc000003f0000000020bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004000003ff00000000ff80000000811ffc000009f00000001023fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 0 c in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W0C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000000ff,
      0xf8000000000000007ff00000000ff80000000019ffc00000df00000000033fff
    ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000000803ff00000000ff80000001011ffc000049f00000002023fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000000807ff000000007f80000001009ffc000045f00000002013fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000100003ff00000002ff80000000013ffc000009f00000000027fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000100007ff000000027f8000000000bffc000005f00000000017fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000100803ff000000027f80000001003ffc000041f00000002007fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000200003ff00000000ff80000000015ffc00000bf0000000002bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000200007ff000000007f8000000000dffc000007f0000000001bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000200803ff000000007f80000001005ffc000043f0000000200bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000300003ff000000027f80000000007ffc000003f0000000000ffff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000400003ff00000020ff80000000111ffc000009f00000000223fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000400007ff000000207f80000000109ffc000005f00000000213fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000400803ff000000207f80000001101ffc000041f00000002203fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000500003ff000000227f80000000103ffc000001f00000000207fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000600003ff000000207f80000000105ffc000003f0000000020bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004000003ff00000000ff80000000811ffc000009f00000001023fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 0 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W0Code (i : Fin 16) : ℕ :=
  (#[87, 137, 95, 3, 2, 11, 45, 44, 53, 1, 133, 91, 305, 7, 49, 136] : Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W0L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W0Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W0R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W0Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W0Common :
    candidate27Grouped20254Genus1ColumnBasis1W0.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W0Enough :
    candidate27Grouped20254Genus1ColumnBasis1W0.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W0
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W0C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W0L
    candidate27Grouped20254Genus1ColumnBasis1W0R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 16 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W16 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000004ff,
      0xf8000000004000007ff000000007f80000000809ffc000005f00000001013fff
    ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004000803ff000000007f80000001801ffc000041f00000003003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004100003ff000000027f80000000803ffc000001f00000001007fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004200003ff000000007f80000000805ffc000003f0000000100bfff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000004ff,
        0xf8000000004400003ff000000207f80000000901ffc000001f00000001203fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000000003ff00000004ff80000000031ffc000009f00000000063fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000000007ff000000047f80000000029ffc000005f00000000053fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000000803ff000000047f80000001021ffc000041f00000002043fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000100003ff000000067f80000000023ffc000001f00000000047fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000200003ff000000047f80000000025ffc000003f0000000004bfff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000000ff,
        0xf8000000000400003ff000000247f80000000121ffc000001f00000000243fff
      ],
    freelyPackedNat%[
        0x8000000000000001f800000200003ffc0000004ff,
        0xf8000000004000003ff000000047f80000000821ffc000001f00000001043fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000000003ff00000200ff80000004011ffc000009f00000008023fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000000007ff000002007f80000004009ffc000005f00000008013fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000000803ff000002007f80000005001ffc000041f0000000a003fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000100003ff000002027f80000004003ffc000001f00000008007fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 16 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W16C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000000f800000200003ffc0000004ff,
      0xf8000000004000007ff000000007f80000000809ffc000005f00000001013fff
    ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004000803ff000000007f80000001801ffc000041f00000003003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004100003ff000000027f80000000803ffc000001f00000001007fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004200003ff000000007f80000000805ffc000003f0000000100bfff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000004ff,
              0xf8000000004400003ff000000207f80000000901ffc000001f00000001203fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000000003ff00000004ff80000000031ffc000009f00000000063fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000000007ff000000047f80000000029ffc000005f00000000053fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000000803ff000000047f80000001021ffc000041f00000002043fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000100003ff000000067f80000000023ffc000001f00000000047fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000200003ff000000047f80000000025ffc000003f0000000004bfff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000000ff,
              0xf8000000000400003ff000000247f80000000121ffc000001f00000000243fff
            ],
          freelyPackedNat%[
              0x8000000000000001f800000200003ffc0000004ff,
              0xf8000000004000003ff000000047f80000000821ffc000001f00000001043fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000000003ff00000200ff80000004011ffc000009f00000008023fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000000007ff000002007f80000004009ffc000005f00000008013fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000000803ff000002007f80000005001ffc000041f0000000a003fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000100003ff000002027f80000004003ffc000001f00000008007fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 16 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W16Code (i : Fin 16) : ℕ :=
  (#[94, 431, 10, 52, 304, 130, 88, 179, 4, 46, 175, 178, 139, 97, 475, 13] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W16L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W16Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W16R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W16Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W16Common :
    candidate27Grouped20254Genus1ColumnBasis1W16.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W16Enough :
    candidate27Grouped20254Genus1ColumnBasis1W16.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W16
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W16C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W16L
    candidate27Grouped20254Genus1ColumnBasis1W16R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 32 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W32 : List ℕ :=
  [freelyPackedNat%[
      0x8000000000000002f800000200003ffc0000000ff,
      0xf8000000000200003ff000002007f80000004005ffc000003f0000000800bfff
    ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000000ff,
        0xf8000000000400003ff000002207f80000004101ffc000001f00000008203fff
      ],
    freelyPackedNat%[
        0x8000000000000002f800000200003ffc0000004ff,
        0xf8000000004000003ff000002007f80000004801ffc000001f00000009003fff
      ],
    freelyPackedNat%[
        0x8000000000000003f800000200003ffc0000000ff,
        0xf8000000000000003ff000002047f80000004021ffc000001f00000008043fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000000003ff00000400ff80000010011ffc000009f00000020023fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000000007ff000004007f80000010009ffc000005f00000020013fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000000803ff000004007f80000011001ffc000041f00000022003fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000100003ff000004027f80000010003ffc000001f00000020007fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000200003ff000004007f80000010005ffc000003f0000002000bfff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000000ff,
        0xf8000000000400003ff000004207f80000010101ffc000001f00000020203fff
      ],
    freelyPackedNat%[
        0x8000000000000004f800000200003ffc0000004ff,
        0xf8000000004000003ff000004007f80000010801ffc000001f00000021003fff
      ],
    freelyPackedNat%[
        0x8000000000000005f800000200003ffc0000000ff,
        0xf8000000000000003ff000004047f80000010021ffc000001f00000020043fff
      ],
    freelyPackedNat%[
        0x8000000000000006f800000200003ffc0000000ff,
        0xf8000000000000003ff000006007f80000014001ffc000001f00000028003fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000000000bff00000800ff80000020011ffc000109f00000040023fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf800000000000000fff000008007f80000020009ffc000105f00000040013fff
      ],
    freelyPackedNat%[
        0x8000000000000000f800000200003ffc0000000ff,
        0xf8000000000000203ff00000008ff80000000051ffc000019f000000000a3fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 32 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W32C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000000000000002f800000200003ffc0000000ff,
      0xf8000000000200003ff000002007f80000004005ffc000003f0000000800bfff
    ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000000ff,
              0xf8000000000400003ff000002207f80000004101ffc000001f00000008203fff
            ],
          freelyPackedNat%[
              0x8000000000000002f800000200003ffc0000004ff,
              0xf8000000004000003ff000002007f80000004801ffc000001f00000009003fff
            ],
          freelyPackedNat%[
              0x8000000000000003f800000200003ffc0000000ff,
              0xf8000000000000003ff000002047f80000004021ffc000001f00000008043fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000000003ff00000400ff80000010011ffc000009f00000020023fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000000007ff000004007f80000010009ffc000005f00000020013fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000000803ff000004007f80000011001ffc000041f00000022003fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000100003ff000004027f80000010003ffc000001f00000020007fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000200003ff000004007f80000010005ffc000003f0000002000bfff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000000ff,
              0xf8000000000400003ff000004207f80000010101ffc000001f00000020203fff
            ],
          freelyPackedNat%[
              0x8000000000000004f800000200003ffc0000004ff,
              0xf8000000004000003ff000004007f80000010801ffc000001f00000021003fff
            ],
          freelyPackedNat%[
              0x8000000000000005f800000200003ffc0000000ff,
              0xf8000000000000003ff000004047f80000010021ffc000001f00000020043fff
            ],
          freelyPackedNat%[
              0x8000000000000006f800000200003ffc0000000ff,
              0xf8000000000000003ff000006007f80000014001ffc000001f00000028003fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000000000bff00000800ff80000020011ffc000109f00000040023fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf800000000000000fff000008007f80000020009ffc000105f00000040013fff
            ],
          freelyPackedNat%[
              0x8000000000000000f800000200003ffc0000000ff,
              0xf8000000000000203ff00000008ff80000000051ffc000019f000000000a3fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 32 code in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W32Code (i : Fin 16) : ℕ :=
  (#[55, 307, 433, 181, 141, 99, 477, 15, 57, 309, 435, 183, 561, 142, 100, 131] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W32L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W32Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W32R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W32Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W32Common :
    candidate27Grouped20254Genus1ColumnBasis1W32.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W32Enough :
    candidate27Grouped20254Genus1ColumnBasis1W32.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide) candidate27Grouped20254Genus1ColumnBasis1W32
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W32C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W32L
    candidate27Grouped20254Genus1ColumnBasis1W32R (by decide +kernel)

end Freely290
