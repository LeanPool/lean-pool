/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 240

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 240 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W240 : List ℕ :=
  [freelyPackedNat%[
      0x20008000000000000800f820000200003ffc8000000ff,
      0xf8080000000000203ff080000087f82000000041ffc000011f04000000083fff
    ],
    freelyPackedNat%[
        0x20008000000000000800f820000200003ffc8000100ff,
        0xf8080000002000003ff080000407f82000000201ffc000001f04000000403fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400000003ff00008000ff80000200011ffc000009f00000400023fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400000007ff000080007f80000200009ffc000005f00000400013fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400000803ff000080007f80000201001ffc000041f00000402003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400100003ff000080027f80000200003ffc000001f00000400007fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400200003ff000080007f80000200005ffc000003f0000040000bfff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004000ff,
        0xf8000000400400003ff000080207f80000200101ffc000001f00000400203fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200003ffc0004004ff,
        0xf8000000404000003ff000080007f80000200801ffc000001f00000401003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100001f800002200003ffc0004000ff,
        0xf8000000400000003ff000080047f80000200021ffc000001f00000400043fff
      ],
    freelyPackedNat%[
        0x2000008000000002100002f800002200003ffc0004000ff,
        0xf8000000400000003ff000082007f80000204001ffc000001f00000408003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100004f800002200003ffc0004000ff,
        0xf8000000400000003ff000084007f80000210001ffc000001f00000420003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000000003ff00000000ff80002000011ffc000009f00004000023fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000000007ff000000007f80002000009ffc000005f00004000013fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000000803ff000000007f80002001001ffc000041f00004002003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000100003ff000000027f80002000003ffc000001f00004000007fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 240 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W240C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20008000000000000800f820000200003ffc8000000ff,
      0xf8080000000000203ff080000087f82000000041ffc000011f04000000083fff
    ],
          freelyPackedNat%[
              0x20008000000000000800f820000200003ffc8000100ff,
              0xf8080000002000003ff080000407f82000000201ffc000001f04000000403fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400000003ff00008000ff80000200011ffc000009f00000400023fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400000007ff000080007f80000200009ffc000005f00000400013fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400000803ff000080007f80000201001ffc000041f00000402003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400100003ff000080027f80000200003ffc000001f00000400007fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400200003ff000080007f80000200005ffc000003f0000040000bfff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004000ff,
              0xf8000000400400003ff000080207f80000200101ffc000001f00000400203fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200003ffc0004004ff,
              0xf8000000404000003ff000080007f80000200801ffc000001f00000401003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100001f800002200003ffc0004000ff,
              0xf8000000400000003ff000080047f80000200021ffc000001f00000400043fff
            ],
          freelyPackedNat%[
              0x2000008000000002100002f800002200003ffc0004000ff,
              0xf8000000400000003ff000082007f80000204001ffc000001f00000408003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100004f800002200003ffc0004000ff,
              0xf8000000400000003ff000084007f80000210001ffc000001f00000420003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000000003ff00000000ff80002000011ffc000009f00004000023fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000000007ff000000007f80002000009ffc000005f00004000013fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000000803ff000000007f80002001001ffc000041f00004002003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000100003ff000000027f80002000003ffc000001f00004000007fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 240 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W240Code (i : Fin 16) : ℕ :=
  (#[246, 372, 146, 104, 482, 20, 62, 314, 440, 188, 566, 650, 150, 108, 486, 24] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W240L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W240Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W240R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W240Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W240Common :
    candidate27Grouped20254Genus1ColumnBasis1W240.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W240Enough :
    candidate27Grouped20254Genus1ColumnBasis1W240.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W240
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W240C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W240L
    candidate27Grouped20254Genus1ColumnBasis1W240R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 256 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W256 : List ℕ :=
  [freelyPackedNat%[
      0x8000088000000408000000f800000280003ffc0010000ff,
      0xf8000004000200003ff000000007f80002000005ffc000003f0000400000bfff
    ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010000ff,
        0xf8000004000400003ff000000207f80002000101ffc000001f00004000203fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280003ffc0010004ff,
        0xf8000004004000003ff000000007f80002000801ffc000001f00004001003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000001f800000280003ffc0010000ff,
        0xf8000004000000003ff000000047f80002000021ffc000001f00004000043fff
      ],
    freelyPackedNat%[
        0x8000088000000408000002f800000280003ffc0010000ff,
        0xf8000004000000003ff000002007f80002004001ffc000001f00004008003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000004f800000280003ffc0010000ff,
        0xf8000004000000003ff000004007f80002010001ffc000001f00004020003fff
      ],
    freelyPackedNat%[
        0x8000000000000008f800001200083ffc0000280ff,
        0xf8000000001000403ff000000907f80000000481ffc000021f00000000903fff
      ],
    freelyPackedNat%[
        0x8000000000000100f800000200083ffc0000200ff,
        0xf8000001000002403ff000200807f80000800401ffc000421f00001000803fff
      ],
    freelyPackedNat%[
        0x8000000000000108f800001200003ffc0000080ff,
        0xf8000001001002003ff000200107f80000800081ffc000401f00001000103fff
      ],
    freelyPackedNat%[
        0x8000000000001000f800000220083ffc0000600ff,
        0xf8000000008000403ff000001807f80000002401ffc000021f00000004803fff
      ],
    freelyPackedNat%[
        0x8000000000001008f800001220003ffc0000480ff,
        0xf8000000009000003ff000001107f80000002081ffc000001f00000004103fff
      ],
    freelyPackedNat%[
        0x8000000000001100f800000220003ffc0000400ff,
        0xf8000001008002003ff000201007f80000802001ffc000401f00001004003fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf800000000000800bff000008007f80080020001ffc010101f00100040003fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080000ff,
        0xf8000000000008203ff000000087f80080000041ffc010011f00100000083fff
      ],
    freelyPackedNat%[
        0x8000004000000200f800400200403ffc0080100ff,
        0xf8000000002008003ff000000407f80080000201ffc010001f00100000403fff
      ],
    freelyPackedNat%[
        0x8000100000000400f800000200083ffc0000210ff,
        0xf8000000080000403ff000020807f80000080401ffc000021f00000100803fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 256 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W256C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000088000000408000000f800000280003ffc0010000ff,
      0xf8000004000200003ff000000007f80002000005ffc000003f0000400000bfff
    ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010000ff,
              0xf8000004000400003ff000000207f80002000101ffc000001f00004000203fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280003ffc0010004ff,
              0xf8000004004000003ff000000007f80002000801ffc000001f00004001003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000001f800000280003ffc0010000ff,
              0xf8000004000000003ff000000047f80002000021ffc000001f00004000043fff
            ],
          freelyPackedNat%[
              0x8000088000000408000002f800000280003ffc0010000ff,
              0xf8000004000000003ff000002007f80002004001ffc000001f00004008003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000004f800000280003ffc0010000ff,
              0xf8000004000000003ff000004007f80002010001ffc000001f00004020003fff
            ],
          freelyPackedNat%[
              0x8000000000000008f800001200083ffc0000280ff,
              0xf8000000001000403ff000000907f80000000481ffc000021f00000000903fff
            ],
          freelyPackedNat%[
              0x8000000000000100f800000200083ffc0000200ff,
              0xf8000001000002403ff000200807f80000800401ffc000421f00001000803fff
            ],
          freelyPackedNat%[
              0x8000000000000108f800001200003ffc0000080ff,
              0xf8000001001002003ff000200107f80000800081ffc000401f00001000103fff
            ],
          freelyPackedNat%[
              0x8000000000001000f800000220083ffc0000600ff,
              0xf8000000008000403ff000001807f80000002401ffc000021f00000004803fff
            ],
          freelyPackedNat%[
              0x8000000000001008f800001220003ffc0000480ff,
              0xf8000000009000003ff000001107f80000002081ffc000001f00000004103fff
            ],
          freelyPackedNat%[
              0x8000000000001100f800000220003ffc0000400ff,
              0xf8000001008002003ff000201007f80000802001ffc000401f00001004003fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf800000000000800bff000008007f80080020001ffc010101f00100040003fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080000ff,
              0xf8000000000008203ff000000087f80080000041ffc010011f00100000083fff
            ],
          freelyPackedNat%[
              0x8000004000000200f800400200403ffc0080100ff,
              0xf8000000002008003ff000000407f80080000201ffc010001f00100000403fff
            ],
          freelyPackedNat%[
              0x8000100000000400f800000200083ffc0000210ff,
              0xf8000000080000403ff000020807f80000080401ffc000021f00000100803fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 256 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W256Code (i : Fin 16) : ℕ :=
  (#[66, 318, 444, 192, 570, 654, 261, 400, 274, 390, 264, 526, 702, 240, 366, 396] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W256L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W256Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W256R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W256Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W256Common :
    candidate27Grouped20254Genus1ColumnBasis1W256.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W256Enough :
    candidate27Grouped20254Genus1ColumnBasis1W256.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W256
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W256C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W256L
    candidate27Grouped20254Genus1ColumnBasis1W256R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 272 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W272 : List ℕ :=
  [freelyPackedNat%[
      0x8000100000000408f800001200003ffc0000090ff,
      0xf8000000081000003ff000020107f80000080081ffc000001f00000100103fff
    ],
    freelyPackedNat%[
        0x8000100000000500f800000200003ffc0000010ff,
        0xf8000001080002003ff000220007f80000880001ffc000401f00001100003fff
      ],
    freelyPackedNat%[
        0x8000100000001400f800000220003ffc0000410ff,
        0xf8000000088000003ff000021007f80000082001ffc000001f00000104003fff
      ],
    freelyPackedNat%[
        0x8000200000010000f800000200103ffc0000820ff,
        0xf8000000310000003ff000040007f80000108001ffc000081f00000210003fff
      ],
    freelyPackedNat%[
        0x8000200000010010f800000300003ffc0000020ff,
        0xf8000010300000003ff000040007f80008100001ffc002001f00010200003fff
      ],
    freelyPackedNat%[
        0x8006000000000000f800100200103ffc0040800ff,
        0xf8000080010000003ff001000007f80020008001ffc000081f00040010003fff
      ],
    freelyPackedNat%[
        0x8006000000000010f800100300003ffc0040000ff,
        0xf8000090000000003ff001000007f80028000001ffc002001f00050000003fff
      ],
    freelyPackedNat%[
        0x8400000000000000f880000204103ffc0000800ff,
        0xf8200000010800003ff000000007f88000008001ffc400081f10000010003fff
      ],
    freelyPackedNat%[
        0x8400000000000010f880000304003ffc0000000ff,
        0xf8200010000800003ff000000007f88008000001ffc402001f10010000003fff
      ],
    freelyPackedNat%[
        0x20008000000000000800f820000200103ffc8000800ff,
        0xf8080000010000003ff080000007f82000008001ffc000081f04000010003fff
      ],
    freelyPackedNat%[
        0x20008000000000000810f820000300003ffc8000000ff,
        0xf8080010000000003ff080000007f82008000001ffc002001f04010000003fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000080003ff20000000ff90000000011ffc800009f20000000023fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000080007ff200000007f90000000009ffc800005f20000000013fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000080803ff200000007f90000001001ffc800041f20000002003fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000180003ff200000027f90000000003ffc800001f20000000007fff
      ],
    freelyPackedNat%[
        0x400008800000000008000f800000208003ffc0000000ff,
        0xf8400000000280003ff200000007f90000000005ffc800003f2000000000bfff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 272 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W272C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000100000000408f800001200003ffc0000090ff,
      0xf8000000081000003ff000020107f80000080081ffc000001f00000100103fff
    ],
          freelyPackedNat%[
              0x8000100000000500f800000200003ffc0000010ff,
              0xf8000001080002003ff000220007f80000880001ffc000401f00001100003fff
            ],
          freelyPackedNat%[
              0x8000100000001400f800000220003ffc0000410ff,
              0xf8000000088000003ff000021007f80000082001ffc000001f00000104003fff
            ],
          freelyPackedNat%[
              0x8000200000010000f800000200103ffc0000820ff,
              0xf8000000310000003ff000040007f80000108001ffc000081f00000210003fff
            ],
          freelyPackedNat%[
              0x8000200000010010f800000300003ffc0000020ff,
              0xf8000010300000003ff000040007f80008100001ffc002001f00010200003fff
            ],
          freelyPackedNat%[
              0x8006000000000000f800100200103ffc0040800ff,
              0xf8000080010000003ff001000007f80020008001ffc000081f00040010003fff
            ],
          freelyPackedNat%[
              0x8006000000000010f800100300003ffc0040000ff,
              0xf8000090000000003ff001000007f80028000001ffc002001f00050000003fff
            ],
          freelyPackedNat%[
              0x8400000000000000f880000204103ffc0000800ff,
              0xf8200000010800003ff000000007f88000008001ffc400081f10000010003fff
            ],
          freelyPackedNat%[
              0x8400000000000010f880000304003ffc0000000ff,
              0xf8200010000800003ff000000007f88008000001ffc402001f10010000003fff
            ],
          freelyPackedNat%[
              0x20008000000000000800f820000200103ffc8000800ff,
              0xf8080000010000003ff080000007f82000008001ffc000081f04000010003fff
            ],
          freelyPackedNat%[
              0x20008000000000000810f820000300003ffc8000000ff,
              0xf8080010000000003ff080000007f82008000001ffc002001f04010000003fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000080003ff20000000ff90000000011ffc800009f20000000023fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000080007ff200000007f90000000009ffc800005f20000000013fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000080803ff200000007f90000001001ffc800041f20000002003fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000180003ff200000027f90000000003ffc800001f20000000007fff
            ],
          freelyPackedNat%[
              0x400008800000000008000f800000208003ffc0000000ff,
              0xf8400000000280003ff200000007f90000000005ffc800003f2000000000bfff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 272 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W272Code (i : Fin 16) : ℕ :=
  (#[270, 778, 522, 607, 824, 616, 1120, 626, 1130, 624, 1128, 165, 123, 501, 39, 81] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W272L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W272Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W272R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W272Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W272Common :
    candidate27Grouped20254Genus1ColumnBasis1W272.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W272Enough :
    candidate27Grouped20254Genus1ColumnBasis1W272.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W272
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W272C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W272L
    candidate27Grouped20254Genus1ColumnBasis1W272R (by decide +kernel)

end Freely290
