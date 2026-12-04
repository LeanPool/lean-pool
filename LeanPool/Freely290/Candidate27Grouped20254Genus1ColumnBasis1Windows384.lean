/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 384

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 384 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W384 : List ℕ :=
  [freelyPackedNat%[
      0x80048000c00004000000f800018200003ffc0000100ff,
      0xf8000002002000003ff000000407f80001000201ffc000801f00002000403fff
    ],
    freelyPackedNat%[
        0x400008800000000008000f800000208103ffc0000800ff,
        0xf8400000010080003ff200000007f90000008001ffc800081f20000010003fff
      ],
    freelyPackedNat%[
        0x400008800000000008010f800000308003ffc0000000ff,
        0xf8400010000080003ff200000007f90008000001ffc802001f20010000003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060000003ff00001000ff80000040011ffc000009f00000080023fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060000007ff000010007f80000040009ffc000005f00000080013fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060000803ff000010007f80000041001ffc000041f00000082003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060100003ff000010027f80000040003ffc000001f00000080007fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060200003ff000010007f80000040005ffc000003f0000008000bfff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc0003008ff,
        0xf8000000060400003ff000010207f80000040101ffc000001f00000080203fff
      ],
    freelyPackedNat%[
        0x1000008000000001000080f800000240003ffc000300cff,
        0xf8000000064000003ff000010007f80000040801ffc000001f00000081003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000081f800000240003ffc0003008ff,
        0xf8000000060000003ff000010047f80000040021ffc000001f00000080043fff
      ],
    freelyPackedNat%[
        0x1000008000000001000082f800000240003ffc0003008ff,
        0xf8000000060000003ff000012007f80000044001ffc000001f00000088003fff
      ],
    freelyPackedNat%[
        0x1000008000000001000084f800000240003ffc0003008ff,
        0xf8000000060000003ff000014007f80000050001ffc000001f000000a0003fff
      ],
    freelyPackedNat%[
        0x2000008000000002100000f800002200083ffc0004200ff,
        0xf8000000400000403ff000080807f80000200401ffc000021f00000400803fff
      ],
    freelyPackedNat%[
        0x2000008000000002100008f800003200003ffc0004080ff,
        0xf8000000401000003ff000080107f80000200081ffc000001f00000400103fff
      ],
    freelyPackedNat%[
        0x2000008000000002100100f800002200003ffc0004000ff,
        0xf8000001400002003ff000280007f80000a00001ffc000401f00001400003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 384 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W384C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x80048000c00004000000f800018200003ffc0000100ff,
      0xf8000002002000003ff000000407f80001000201ffc000801f00002000403fff
    ],
          freelyPackedNat%[
              0x400008800000000008000f800000208103ffc0000800ff,
              0xf8400000010080003ff200000007f90000008001ffc800081f20000010003fff
            ],
          freelyPackedNat%[
              0x400008800000000008010f800000308003ffc0000000ff,
              0xf8400010000080003ff200000007f90008000001ffc802001f20010000003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060000003ff00001000ff80000040011ffc000009f00000080023fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060000007ff000010007f80000040009ffc000005f00000080013fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060000803ff000010007f80000041001ffc000041f00000082003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060100003ff000010027f80000040003ffc000001f00000080007fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060200003ff000010007f80000040005ffc000003f0000008000bfff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc0003008ff,
              0xf8000000060400003ff000010207f80000040101ffc000001f00000080203fff
            ],
          freelyPackedNat%[
              0x1000008000000001000080f800000240003ffc000300cff,
              0xf8000000064000003ff000010007f80000040801ffc000001f00000081003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000081f800000240003ffc0003008ff,
              0xf8000000060000003ff000010047f80000040021ffc000001f00000080043fff
            ],
          freelyPackedNat%[
              0x1000008000000001000082f800000240003ffc0003008ff,
              0xf8000000060000003ff000012007f80000044001ffc000001f00000088003fff
            ],
          freelyPackedNat%[
              0x1000008000000001000084f800000240003ffc0003008ff,
              0xf8000000060000003ff000014007f80000050001ffc000001f000000a0003fff
            ],
          freelyPackedNat%[
              0x2000008000000002100000f800002200083ffc0004200ff,
              0xf8000000400000403ff000080807f80000200401ffc000021f00000400803fff
            ],
          freelyPackedNat%[
              0x2000008000000002100008f800003200003ffc0004080ff,
              0xf8000000401000003ff000080107f80000200081ffc000001f00000400103fff
            ],
          freelyPackedNat%[
              0x2000008000000002100100f800002200003ffc0004000ff,
              0xf8000001400002003ff000280007f80000a00001ffc000401f00001400003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 384 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W384Code (i : Fin 16) : ℕ :=
  (#[359, 627, 1131, 143, 101, 479, 17, 59, 311, 437, 185, 563, 647, 398, 272, 862] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W384L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W384Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W384R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W384Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W384Common :
    candidate27Grouped20254Genus1ColumnBasis1W384.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W384Enough :
    candidate27Grouped20254Genus1ColumnBasis1W384.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W384
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W384C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W384L
    candidate27Grouped20254Genus1ColumnBasis1W384R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 400 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W400 : List ℕ :=
  [freelyPackedNat%[
      0x2000008000000002101000f800002220003ffc0004400ff,
      0xf8000000408000003ff000081007f80000202001ffc000001f00000404003fff
    ],
    freelyPackedNat%[
        0x2000008000100002100400f800002200003ffc0004010ff,
        0xf8000000480000003ff0000a0007f80000280001ffc000001f00000500003fff
      ],
    freelyPackedNat%[
        0x8000088000000408000000f800000280083ffc0010200ff,
        0xf8000004000000403ff000000807f80002000401ffc000021f00004000803fff
      ],
    freelyPackedNat%[
        0x8000088000000408000008f800001280003ffc0010080ff,
        0xf8000004001000003ff000000107f80002000081ffc000001f00004000103fff
      ],
    freelyPackedNat%[
        0x8000088000000408000100f800000280003ffc0010000ff,
        0xf8000005000002003ff000200007f80002800001ffc000401f00005000003fff
      ],
    freelyPackedNat%[
        0x8000088000000408001000f8000002a0003ffc0010400ff,
        0xf8000004008000003ff000001007f80002002001ffc000001f00004004003fff
      ],
    freelyPackedNat%[
        0x8000088000100408000400f800000280003ffc0010010ff,
        0xf8000004080000003ff000020007f80002080001ffc000001f00004100003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000000023ff00200000ff80040000011ffc008009f00080000023fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000000027ff002000007f80040000009ffc008005f00080000013fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000000823ff002000007f80040001001ffc008041f00080002003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000100023ff002000027f80040000003ffc008001f00080000007fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000200023ff002000007f80040000005ffc008003f0008000000bfff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000000ff,
        0xf8000100000400023ff002000207f80040000101ffc008001f00080000203fff
      ],
    freelyPackedNat%[
        0x10000808000000070000000f800200200003ffc0000004ff,
        0xf8000100004000023ff002000007f80040000801ffc008001f00080001003fff
      ],
    freelyPackedNat%[
        0x10000808000000070000001f800200200003ffc0000000ff,
        0xf8000100000000023ff002000047f80040000021ffc008001f00080000043fff
      ],
    freelyPackedNat%[
        0x10000808000000070000002f800200200003ffc0000000ff,
        0xf8000100000000023ff002002007f80040004001ffc008001f00080008003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 400 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W400C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x2000008000000002101000f800002220003ffc0004400ff,
      0xf8000000408000003ff000081007f80000202001ffc000001f00000404003fff
    ],
          freelyPackedNat%[
              0x2000008000100002100400f800002200003ffc0004010ff,
              0xf8000000480000003ff0000a0007f80000280001ffc000001f00000500003fff
            ],
          freelyPackedNat%[
              0x8000088000000408000000f800000280083ffc0010200ff,
              0xf8000004000000403ff000000807f80002000401ffc000021f00004000803fff
            ],
          freelyPackedNat%[
              0x8000088000000408000008f800001280003ffc0010080ff,
              0xf8000004001000003ff000000107f80002000081ffc000001f00004000103fff
            ],
          freelyPackedNat%[
              0x8000088000000408000100f800000280003ffc0010000ff,
              0xf8000005000002003ff000200007f80002800001ffc000401f00005000003fff
            ],
          freelyPackedNat%[
              0x8000088000000408001000f8000002a0003ffc0010400ff,
              0xf8000004008000003ff000001007f80002002001ffc000001f00004004003fff
            ],
          freelyPackedNat%[
              0x8000088000100408000400f800000280003ffc0010010ff,
              0xf8000004080000003ff000020007f80002080001ffc000001f00004100003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000000023ff00200000ff80040000011ffc008009f00080000023fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000000027ff002000007f80040000009ffc008005f00080000013fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000000823ff002000007f80040001001ffc008041f00080002003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000100023ff002000027f80040000003ffc008001f00080000007fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000200023ff002000007f80040000005ffc008003f0008000000bfff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000000ff,
              0xf8000100000400023ff002000207f80040000101ffc008001f00080000203fff
            ],
          freelyPackedNat%[
              0x10000808000000070000000f800200200003ffc0000004ff,
              0xf8000100004000023ff002000007f80040000801ffc008001f00080001003fff
            ],
          freelyPackedNat%[
              0x10000808000000070000001f800200200003ffc0000000ff,
              0xf8000100000000023ff002000047f80040000021ffc008001f00080000043fff
            ],
          freelyPackedNat%[
              0x10000808000000070000002f800200200003ffc0000000ff,
              0xf8000100000000023ff002002007f80040004001ffc008001f00080008003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 400 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W400Code (i : Fin 16) : ℕ :=
  (#[524, 776, 402, 276, 948, 528, 780, 155, 113, 491, 29, 71, 323, 449, 197, 575] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W400L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W400Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W400R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W400Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W400Common :
    candidate27Grouped20254Genus1ColumnBasis1W400.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W400Enough :
    candidate27Grouped20254Genus1ColumnBasis1W400.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W400
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W400C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W400L
    candidate27Grouped20254Genus1ColumnBasis1W400R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 416 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W416 : List ℕ :=
  [freelyPackedNat%[
      0x10000808000000070000004f800200200003ffc0000000ff,
      0xf8000100000000023ff002004007f80040010001ffc008001f00080020003fff
    ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf801000000004000bff020008007f80800020001ffc100101f01000040003fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000000ff,
        0xf8010000000040203ff020000087f80800000041ffc100011f01000000083fff
      ],
    freelyPackedNat%[
        0x20000108080040000000000f800000600003ffc0000100ff,
        0xf8010000002040003ff020000407f80800000201ffc100001f01000000403fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc00000000000010bff800008007fc0000020001ffe000101f80000040003fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000000ff,
        0xfc000000000000303ff800000087fc0000000041ffe000011f80000000083fff
      ],
    freelyPackedNat%[
        0x20080000c000000000000000fc00000200043ffc0000100ff,
        0xfc000000002000103ff800000407fc0000000201ffe000001f80000000403fff
      ],
    freelyPackedNat%[
        0x8000204000010200f800400200403ffc0080020ff,
        0xf8000000300008003ff000040007f80080100001ffc010001f00100200003fff
      ],
    freelyPackedNat%[
        0x8006004000000200f800500200403ffc00c0000ff,
        0xf8000080000008003ff001000007f800a0000001ffc010001f00140000003fff
      ],
    freelyPackedNat%[
        0x8400004000000200f880400204403ffc0080000ff,
        0xf8200000000808003ff000000007f88080000001ffc410001f10100000003fff
      ],
    freelyPackedNat%[
        0x10008100000000000000f810000202103ffc4000802ff,
        0xf8060000010000003ff040000007f81000008001ffc000081f02000010003fff
      ],
    freelyPackedNat%[
        0x10008100000000000010f810000302003ffc4000002ff,
        0xf8060010000000003ff040000007f81008000001ffc002001f02010000003fff
      ],
    freelyPackedNat%[
        0x20008000004000000a00f820400200403ffc8080000ff,
        0xf8080000000008003ff080000007f82080000001ffc010001f04100000003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000000f800018200103ffc0000800ff,
        0xf8000002010000003ff000000007f80001008001ffc000881f00002010003fff
      ],
    freelyPackedNat%[
        0x80048000c00004000010f800018300003ffc0000000ff,
        0xf8000012000000003ff000000007f80009000001ffc002801f00012000003fff
      ],
    freelyPackedNat%[
        0x100008000000800c20000f800020200023ffc0000000ff,
        0xf8000008000000013ff00040000ff80004000011ffc001009f00008000023fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 416 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W416C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x10000808000000070000004f800200200003ffc0000000ff,
      0xf8000100000000023ff002004007f80040010001ffc008001f00080020003fff
    ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf801000000004000bff020008007f80800020001ffc100101f01000040003fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000000ff,
              0xf8010000000040203ff020000087f80800000041ffc100011f01000000083fff
            ],
          freelyPackedNat%[
              0x20000108080040000000000f800000600003ffc0000100ff,
              0xf8010000002040003ff020000407f80800000201ffc100001f01000000403fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc00000000000010bff800008007fc0000020001ffe000101f80000040003fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000000ff,
              0xfc000000000000303ff800000087fc0000000041ffe000011f80000000083fff
            ],
          freelyPackedNat%[
              0x20080000c000000000000000fc00000200043ffc0000100ff,
              0xfc000000002000103ff800000407fc0000000201ffe000001f80000000403fff
            ],
          freelyPackedNat%[
              0x8000204000010200f800400200403ffc0080020ff,
              0xf8000000300008003ff000040007f80080100001ffc010001f00100200003fff
            ],
          freelyPackedNat%[
              0x8006004000000200f800500200403ffc00c0000ff,
              0xf8000080000008003ff001000007f800a0000001ffc010001f00140000003fff
            ],
          freelyPackedNat%[
              0x8400004000000200f880400204403ffc0080000ff,
              0xf8200000000808003ff000000007f88080000001ffc410001f10100000003fff
            ],
          freelyPackedNat%[
              0x10008100000000000000f810000202103ffc4000802ff,
              0xf8060000010000003ff040000007f81000008001ffc000081f02000010003fff
            ],
          freelyPackedNat%[
              0x10008100000000000010f810000302003ffc4000002ff,
              0xf8060010000000003ff040000007f81008000001ffc002001f02010000003fff
            ],
          freelyPackedNat%[
              0x20008000004000000a00f820400200403ffc8080000ff,
              0xf8080000000008003ff080000007f82080000001ffc010001f04100000003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000000f800018200103ffc0000800ff,
              0xf8000002010000003ff000000007f80001008001ffc000881f00002010003fff
            ],
          freelyPackedNat%[
              0x80048000c00004000010f800018300003ffc0000000ff,
              0xf8000012000000003ff000000007f80009000001ffc002801f00012000003fff
            ],
          freelyPackedNat%[
              0x100008000000800c20000f800020200023ffc0000000ff,
              0xf8000008000000013ff00040000ff80004000011ffc001009f00008000023fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 416 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W416Code (i : Fin 16) : ℕ :=
  (#[659, 706, 244, 370, 713, 251, 377, 828, 1206, 1298, 623, 1127, 1296, 611, 992, 151] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W416L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W416Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W416R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W416Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W416Common :
    candidate27Grouped20254Genus1ColumnBasis1W416.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W416Enough :
    candidate27Grouped20254Genus1ColumnBasis1W416.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W416
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W416C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W416L
    candidate27Grouped20254Genus1ColumnBasis1W416R (by decide +kernel)

end Freely290
