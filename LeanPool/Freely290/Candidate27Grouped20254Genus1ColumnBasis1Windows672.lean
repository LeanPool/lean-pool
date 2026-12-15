/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 672

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 672 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W672 : List ℕ :=
  [freelyPackedNat%[
      0x4008040000000006000f80c00020100bffc3800040ff,
      0xf800c000000020803ff010000007f80400001001ffc080041f00800002003fff
    ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000120003ff010000027f80400000003ffc080001f00800000007fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000220003ff010000007f80400000005ffc080003f0080000000bfff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000420003ff010000207f80400000101ffc080001f00800000203fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800044ff,
        0xf800c000004020003ff010000007f80400000801ffc080001f00800001003fff
      ],
    freelyPackedNat%[
        0x4008040000000006001f80c00020100bffc3800040ff,
        0xf800c000000020003ff010000047f80400000021ffc080001f00800000043fff
      ],
    freelyPackedNat%[
        0x4008040000000006002f80c00020100bffc3800040ff,
        0xf800c000000020003ff010002007f80400004001ffc080001f00800008003fff
      ],
    freelyPackedNat%[
        0x4008040000000006004f80c00020100bffc3800040ff,
        0xf800c000000020003ff010004007f80400010001ffc080001f00800020003fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf800060000001000bff00c008007f80100020001ffc020101f00200040003fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000010203ff00c000087f80100000041ffc020011f00200000083fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100100ff,
        0xf8000600002010003ff00c000407f80100000201ffc020001f00200000403fff
      ],
    freelyPackedNat%[
        0x500008800000800c28000f800020208023ffc0000000ff,
        0xf8400008000080013ff200400007f90004000001ffc801001f20008000003fff
      ],
    freelyPackedNat%[
        0x1010008100000001000080f810000242003ffc400300aff,
        0xf8060000060000003ff040010007f81000040001ffc000001f02000080003fff
      ],
    freelyPackedNat%[
        0x1080048000c00005000080f800018240003ffc0003008ff,
        0xf8000002060000003ff000010007f80001040001ffc000801f00002080003fff
      ],
    freelyPackedNat%[
        0x4008208000004200000220f800404200603ffc0088000ff,
        0xf8000000800009003ff000100007f80080400001ffc010201f00100800003fff
      ],
    freelyPackedNat%[
        0x6008208000000202100020f800006200203ffc000c000ff,
        0xf8000000c00001003ff000180007f80000600001ffc000201f00000c00003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 672 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W672C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x4008040000000006000f80c00020100bffc3800040ff,
      0xf800c000000020803ff010000007f80400001001ffc080041f00800002003fff
    ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000120003ff010000027f80400000003ffc080001f00800000007fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000220003ff010000007f80400000005ffc080003f0080000000bfff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000420003ff010000207f80400000101ffc080001f00800000203fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800044ff,
              0xf800c000004020003ff010000007f80400000801ffc080001f00800001003fff
            ],
          freelyPackedNat%[
              0x4008040000000006001f80c00020100bffc3800040ff,
              0xf800c000000020003ff010000047f80400000021ffc080001f00800000043fff
            ],
          freelyPackedNat%[
              0x4008040000000006002f80c00020100bffc3800040ff,
              0xf800c000000020003ff010002007f80400004001ffc080001f00800008003fff
            ],
          freelyPackedNat%[
              0x4008040000000006004f80c00020100bffc3800040ff,
              0xf800c000000020003ff010004007f80400010001ffc080001f00800020003fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf800060000001000bff00c008007f80100020001ffc020101f00200040003fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000010203ff00c000087f80100000041ffc020011f00200000083fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100100ff,
              0xf8000600002010003ff00c000407f80100000201ffc020001f00200000403fff
            ],
          freelyPackedNat%[
              0x500008800000800c28000f800020208023ffc0000000ff,
              0xf8400008000080013ff200400007f90004000001ffc801001f20008000003fff
            ],
          freelyPackedNat%[
              0x1010008100000001000080f810000242003ffc400300aff,
              0xf8060000060000003ff040010007f81000040001ffc000001f02000080003fff
            ],
          freelyPackedNat%[
              0x1080048000c00005000080f800018240003ffc0003008ff,
              0xf8000002060000003ff000010007f80001040001ffc000801f00002080003fff
            ],
          freelyPackedNat%[
              0x4008208000004200000220f800404200603ffc0088000ff,
              0xf8000000800009003ff000100007f80080400001ffc010201f00100800003fff
            ],
          freelyPackedNat%[
              0x6008208000000202100020f800006200203ffc000c000ff,
              0xf8000000c00001003ff000180007f80000600001ffc000201f00000c00003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 672 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W672Code (i : Fin 16) : ℕ :=
  (#[495, 33, 75, 327, 453, 201, 579, 663, 703, 241, 367, 1089, 749, 737, 912, 861] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W672L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W672Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W672R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W672Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W672Common :
    candidate27Grouped20254Genus1ColumnBasis1W672.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W672Enough :
    candidate27Grouped20254Genus1ColumnBasis1W672.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W672
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W672C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W672L
    candidate27Grouped20254Genus1ColumnBasis1W672R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 688 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W688 : List ℕ :=
  [freelyPackedNat%[
      0xc008288000000608000020f800004280203ffc0018000ff,
      0xf8000004800001003ff000100007f80002400001ffc000201f00004800003fff
    ],
    freelyPackedNat%[
        0x10010808100000070000000f810200202003ffc4000002ff,
        0xf8060100000000023ff042000007f81040000001ffc008001f02080000003fff
      ],
    freelyPackedNat%[
        0x10080848000c00074000000f800218200003ffc0000000ff,
        0xf8000102000000023ff002000007f80041000001ffc008801f00082000003fff
      ],
    freelyPackedNat%[
        0x21000108080040001000080f800000640003ffc0003008ff,
        0xf8010000060040003ff020010007f80800040001ffc100001f01000080003fff
      ],
    freelyPackedNat%[
        0x30000908080040070000000f800200600003ffc0000000ff,
        0xf8010100000040023ff022000007f80840000001ffc108001f01080000003fff
      ],
    freelyPackedNat%[
        0x40400008a00080000008000f840000a08013ffd0000000ff,
        0xf8500000000080083ff300000007f94000000001ffca00001f28000000003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000000003ff40000000ffa0000000011ffd000009f40000000023fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000000007ff400000007fa0000000009ffd000005f40000000013fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000000803ff400000007fa0000001001ffd000041f40000002003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000100003ff400000027fa0000000003ffd000001f40000000007fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000200003ff400000007fa0000000005ffd000003f4000000000bfff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000400003ff400000207fa0000000101ffd000001f40000000203fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000004ff,
        0xfb800000004000003ff400000007fa0000000801ffd000001f40000001003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200001fb00000210003ffe0000000ff,
        0xfb800000000000003ff400000047fa0000000021ffd000001f40000000043fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200002fb00000210003ffe0000000ff,
        0xfb800000000000003ff400002007fa0000004001ffd000001f40000008003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200004fb00000210003ffe0000000ff,
        0xfb800000000000003ff400004007fa0000010001ffd000001f40000020003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 688 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W688C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0xc008288000000608000020f800004280203ffc0018000ff,
      0xf8000004800001003ff000100007f80002400001ffc000201f00004800003fff
    ],
          freelyPackedNat%[
              0x10010808100000070000000f810200202003ffc4000002ff,
              0xf8060100000000023ff042000007f81040000001ffc008001f02080000003fff
            ],
          freelyPackedNat%[
              0x10080848000c00074000000f800218200003ffc0000000ff,
              0xf8000102000000023ff002000007f80041000001ffc008801f00082000003fff
            ],
          freelyPackedNat%[
              0x21000108080040001000080f800000640003ffc0003008ff,
              0xf8010000060040003ff020010007f80800040001ffc100001f01000080003fff
            ],
          freelyPackedNat%[
              0x30000908080040070000000f800200600003ffc0000000ff,
              0xf8010100000040023ff022000007f80840000001ffc108001f01080000003fff
            ],
          freelyPackedNat%[
              0x40400008a00080000008000f840000a08013ffd0000000ff,
              0xf8500000000080083ff300000007f94000000001ffca00001f28000000003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000000003ff40000000ffa0000000011ffd000009f40000000023fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000000007ff400000007fa0000000009ffd000005f40000000013fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000000803ff400000007fa0000001001ffd000041f40000002003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000100003ff400000027fa0000000003ffd000001f40000000007fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000200003ff400000007fa0000000005ffd000003f4000000000bfff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000400003ff400000207fa0000000101ffd000001f40000000203fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000004ff,
              0xfb800000004000003ff400000007fa0000000801ffd000001f40000001003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200001fb00000210003ffe0000000ff,
              0xfb800000000000003ff400000047fa0000000021ffd000001f40000000043fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200002fb00000210003ffe0000000ff,
              0xfb800000000000003ff400002007fa0000004001ffd000001f40000008003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200004fb00000210003ffe0000000ff,
              0xfb800000000000003ff400004007fa0000010001ffd000001f40000020003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 688 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W688Code (i : Fin 16) : ℕ :=
  (#[906, 1253, 995, 748, 1252, 1593, 166, 124, 502, 40, 82, 334, 460, 208, 586, 670] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W688L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W688Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W688R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W688Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W688Common :
    candidate27Grouped20254Genus1ColumnBasis1W688.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W688Enough :
    candidate27Grouped20254Genus1ColumnBasis1W688.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W688
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W688C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W688L
    candidate27Grouped20254Genus1ColumnBasis1W688R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 704 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W704 : List ℕ :=
  [freelyPackedNat%[
      0x20180000c000000001000080fc00000240043ffc0003008ff,
      0xfc000000060000103ff800010007fc0000040001ffe000001f80000080003fff
    ],
    freelyPackedNat%[
        0x21080080c000000070000000fc00200200043ffc0000000ff,
        0xfc000100000000123ff802000007fc0040000001ffe008001f80080000003fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf800380000000004bff000008017f80200020001ffc040101f00400040003fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000000243ff000000097f80200000041ffc040011f00400000083fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600101ff,
        0xf8003800002000043ff000000417f80200000201ffc040001f00400000403fff
      ],
    freelyPackedNat%[
        0x408001203000050040f8000c0200003ffc0020020ff,
        0xf8000060300004003ff000840007f80010100001ffc004001f00020200003fff
      ],
    freelyPackedNat%[
        0x408007003000040040f8001c0200003ffc0060000ff,
        0xf80000e0000004003ff001800007f80030000001ffc004001f00060000003fff
      ],
    freelyPackedNat%[
        0x408401003000040040f8800c0204003ffc0020000ff,
        0xf8200060000804003ff000800007f88010000001ffc404001f10020000003fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c00000002000bff010008007f80400020001ffc080101f00800040003fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000020203ff010000087f80400000041ffc080011f00800000083fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800140ff,
        0xf800c000002020003ff010000407f80400000201ffc080001f00800000403fff
      ],
    freelyPackedNat%[
        0x20408001003000040840f8200c0200003ffc8020000ff,
        0xf8080060000004003ff080800007f82010000001ffc004001f04020000003fff
      ],
    freelyPackedNat%[
        0x110008100000800c20000f810020202023ffc4000002ff,
        0xf8060008000000013ff040400007f81004000001ffc001001f02008000003fff
      ],
    freelyPackedNat%[
        0x180048000c00804c20000f800038200023ffc0000000ff,
        0xf800000a000000013ff000400007f80005000001ffc001801f0000a000003fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200103ffc0100800ff,
        0xf8000600010010003ff00c000007f80100008001ffc020081f00200010003fff
      ],
    freelyPackedNat%[
        0x201028038008000000010f801800300003ffc0100000ff,
        0xf8000610000010003ff00c000007f80108000001ffc022001f00210000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 704 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W704C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20180000c000000001000080fc00000240043ffc0003008ff,
      0xfc000000060000103ff800010007fc0000040001ffe000001f80000080003fff
    ],
          freelyPackedNat%[
              0x21080080c000000070000000fc00200200043ffc0000000ff,
              0xfc000100000000123ff802000007fc0040000001ffe008001f80080000003fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf800380000000004bff000008017f80200020001ffc040101f00400040003fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000000243ff000000097f80200000041ffc040011f00400000083fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600101ff,
              0xf8003800002000043ff000000417f80200000201ffc040001f00400000403fff
            ],
          freelyPackedNat%[
              0x408001203000050040f8000c0200003ffc0020020ff,
              0xf8000060300004003ff000840007f80010100001ffc004001f00020200003fff
            ],
          freelyPackedNat%[
              0x408007003000040040f8001c0200003ffc0060000ff,
              0xf80000e0000004003ff001800007f80030000001ffc004001f00060000003fff
            ],
          freelyPackedNat%[
              0x408401003000040040f8800c0204003ffc0020000ff,
              0xf8200060000804003ff000800007f88010000001ffc404001f10020000003fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c00000002000bff010008007f80400020001ffc080101f00800040003fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000020203ff010000087f80400000041ffc080011f00800000083fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800140ff,
              0xf800c000002020003ff010000407f80400000201ffc080001f00800000403fff
            ],
          freelyPackedNat%[
              0x20408001003000040840f8200c0200003ffc8020000ff,
              0xf8080060000004003ff080800007f82010000001ffc004001f04020000003fff
            ],
          freelyPackedNat%[
              0x110008100000800c20000f810020202023ffc4000002ff,
              0xf8060008000000013ff040400007f81004000001ffc001001f02008000003fff
            ],
          freelyPackedNat%[
              0x180048000c00804c20000f800038200023ffc0000000ff,
              0xf800000a000000013ff000400007f80005000001ffc001801f0000a000003fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200103ffc0100800ff,
              0xf8000600010010003ff00c000007f80100008001ffc020081f00200010003fff
            ],
          freelyPackedNat%[
              0x201028038008000000010f801800300003ffc0100000ff,
              0xf8000610000010003ff00c000007f80108000001ffc022001f00210000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 704 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W704Code (i : Fin 16) : ℕ :=
  (#[755, 1259, 704, 242, 368, 825, 1162, 1172, 705, 243, 369, 1170, 1085, 991, 619,
          1123] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W704L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W704Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W704R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W704Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W704Common :
    candidate27Grouped20254Genus1ColumnBasis1W704.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W704Enough :
    candidate27Grouped20254Genus1ColumnBasis1W704.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W704
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W704C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W704L
    candidate27Grouped20254Genus1ColumnBasis1W704R (by decide +kernel)

end Freely290
