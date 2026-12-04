/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 624

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 624 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W624 : List ℕ :=
  [freelyPackedNat%[
      0x200c0000c800000000008000fc00000208043ffc0000000ff,
      0xfc400000000080103ffa00000007fd0000000001ffe800001fa0000000003fff
    ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200103ffc0020800ff,
        0xf8000060010004003ff000800007f80010008001ffc004081f00020010003fff
      ],
    freelyPackedNat%[
        0x408001003000040050f8000c0300003ffc0020000ff,
        0xf8000070000004003ff000800007f80018000001ffc006001f00030000003fff
      ],
    freelyPackedNat%[
        0x90048100c00004000000f810018202003ffc4000002ff,
        0xf8060002000000003ff040000007f81001000001ffc000801f02002000003fff
      ],
    freelyPackedNat%[
        0x100008000004800c20200f800420200423ffc0080000ff,
        0xf8000008000008013ff000400007f80084000001ffc011001f00108000003fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000010003ff00c00000ff80100000011ffc020009f00200000023fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000010007ff00c000007f80100000009ffc020005f00200000013fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000010803ff00c000007f80100001001ffc020041f00200002003fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000110003ff00c000027f80100000003ffc020001f00200000007fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000210003ff00c000007f80100000005ffc020003f0020000000bfff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100000ff,
        0xf8000600000410003ff00c000207f80100000101ffc020001f00200000203fff
      ],
    freelyPackedNat%[
        0x201028038008000000000f801800200003ffc0100004ff,
        0xf8000600004010003ff00c000007f80100000801ffc020001f00200001003fff
      ],
    freelyPackedNat%[
        0x201028038008000000001f801800200003ffc0100000ff,
        0xf8000600000010003ff00c000047f80100000021ffc020001f00200000043fff
      ],
    freelyPackedNat%[
        0x201028038008000000002f801800200003ffc0100000ff,
        0xf8000600000010003ff00c002007f80100004001ffc020001f00200008003fff
      ],
    freelyPackedNat%[
        0x201028038008000000004f801800200003ffc0100000ff,
        0xf8000600000010003ff00c004007f80100010001ffc020001f00200020003fff
      ],
    freelyPackedNat%[
        0x1400008800000001008080f800000248003ffc0003008ff,
        0xf8400000060080003ff200010007f90000040001ffc800001f20000080003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 624 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W624C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x200c0000c800000000008000fc00000208043ffc0000000ff,
      0xfc400000000080103ffa00000007fd0000000001ffe800001fa0000000003fff
    ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200103ffc0020800ff,
              0xf8000060010004003ff000800007f80010008001ffc004081f00020010003fff
            ],
          freelyPackedNat%[
              0x408001003000040050f8000c0300003ffc0020000ff,
              0xf8000070000004003ff000800007f80018000001ffc006001f00030000003fff
            ],
          freelyPackedNat%[
              0x90048100c00004000000f810018202003ffc4000002ff,
              0xf8060002000000003ff040000007f81001000001ffc000801f02002000003fff
            ],
          freelyPackedNat%[
              0x100008000004800c20200f800420200423ffc0080000ff,
              0xf8000008000008013ff000400007f80084000001ffc011001f00108000003fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000010003ff00c00000ff80100000011ffc020009f00200000023fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000010007ff00c000007f80100000009ffc020005f00200000013fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000010803ff00c000007f80100001001ffc020041f00200002003fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000110003ff00c000027f80100000003ffc020001f00200000007fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000210003ff00c000007f80100000005ffc020003f0020000000bfff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100000ff,
              0xf8000600000410003ff00c000207f80100000101ffc020001f00200000203fff
            ],
          freelyPackedNat%[
              0x201028038008000000000f801800200003ffc0100004ff,
              0xf8000600004010003ff00c000007f80100000801ffc020001f00200001003fff
            ],
          freelyPackedNat%[
              0x201028038008000000001f801800200003ffc0100000ff,
              0xf8000600000010003ff00c000047f80100000021ffc020001f00200000043fff
            ],
          freelyPackedNat%[
              0x201028038008000000002f801800200003ffc0100000ff,
              0xf8000600000010003ff00c002007f80100004001ffc020001f00200008003fff
            ],
          freelyPackedNat%[
              0x201028038008000000004f801800200003ffc0100000ff,
              0xf8000600000010003ff00c004007f80100010001ffc020001f00200020003fff
            ],
          freelyPackedNat%[
              0x1400008800000001008080f800000248003ffc0003008ff,
              0xf8400000060080003ff200010007f90000040001ffc800001f20000080003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 624 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W624Code (i : Fin 16) : ℕ :=
  (#[1679, 615, 1119, 1001, 1080, 157, 115, 493, 31, 73, 325, 451, 199, 577, 661, 753] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W624L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W624Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W624R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W624Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W624Common :
    candidate27Grouped20254Genus1ColumnBasis1W624.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W624Enough :
    candidate27Grouped20254Genus1ColumnBasis1W624.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W624
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W624C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W624L
    candidate27Grouped20254Genus1ColumnBasis1W624R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 640 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W640 : List ℕ :=
  [freelyPackedNat%[
      0x2100008000000802d20000f800022200023ffc0004000ff,
      0xf8000008400000013ff000480007f80004200001ffc001001f00008400003fff
    ],
    freelyPackedNat%[
        0x4008208000200200010020f800004200203ffc0008020ff,
        0xf8000000b00001003ff000140007f80000500001ffc000201f00000a00003fff
      ],
    freelyPackedNat%[
        0x4008208006000200000020f800104200203ffc0048000ff,
        0xf8000080800001003ff001100007f80020400001ffc000201f00040800003fff
      ],
    freelyPackedNat%[
        0x4008208400000200000020f880004204203ffc0008000ff,
        0xf8200000800801003ff000100007f88000400001ffc400201f10000800003fff
      ],
    freelyPackedNat%[
        0x4028208000000200000820f820004200203ffc8008000ff,
        0xf8080000800001003ff080100007f82000400001ffc000201f04000800003fff
      ],
    freelyPackedNat%[
        0x8100088000000c08c20000f800020280023ffc0010000ff,
        0xf800000c000000013ff000400007f80006000001ffc001001f0000c000003fff
      ],
    freelyPackedNat%[
        0x10400808800000070008000f800200208003ffc0000000ff,
        0xf8400100000080023ff202000007f90040000001ffc808001f20080000003fff
      ],
    freelyPackedNat%[
        0x20010108180040000000000f810000602003ffc4000002ff,
        0xf8070000000040003ff060000007f81800000001ffc100001f03000000003fff
      ],
    freelyPackedNat%[
        0x20080148080c40004000000f800018600003ffc0000000ff,
        0xf8010002000040003ff020000007f80801000001ffc100801f01002000003fff
      ],
    freelyPackedNat%[
        0x40000008200084000000200f840400a00413ffd0080000ff,
        0xf8100000000008083ff100000007f84080000001ffc210001f08100000003fff
      ],
    freelyPackedNat%[
        0x42000008200080002100000f840002a00013ffd0004000ff,
        0xf8100000400000083ff100080007f84000200001ffc200001f08000400003fff
      ],
    freelyPackedNat%[
        0x48000088200080408000000f840000a80013ffd0010000ff,
        0xf8100004000000083ff100000007f84002000001ffc200001f08004000003fff
      ],
    freelyPackedNat%[
        0x20081000c100000000000000fc10000202043ffc4000002ff,
        0xfc060000000000103ff840000007fc1000000001ffe000001f82000000003fff
      ],
    freelyPackedNat%[
        0x20088004c000c00004000000fc00018200043ffc0000000ff,
        0xfc000002000000103ff800000007fc0001000001ffe000801f80002000003fff
      ],
    freelyPackedNat%[
        0x22080010c080040000000000fc00000600043ffc0000000ff,
        0xfc010000000040103ff820000007fc0800000001ffe100001f81000000003fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000000043ff00000001ff80200000011ffc040009f00400000023fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 640 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W640C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x2100008000000802d20000f800022200023ffc0004000ff,
      0xf8000008400000013ff000480007f80004200001ffc001001f00008400003fff
    ],
          freelyPackedNat%[
              0x4008208000200200010020f800004200203ffc0008020ff,
              0xf8000000b00001003ff000140007f80000500001ffc000201f00000a00003fff
            ],
          freelyPackedNat%[
              0x4008208006000200000020f800104200203ffc0048000ff,
              0xf8000080800001003ff001100007f80020400001ffc000201f00040800003fff
            ],
          freelyPackedNat%[
              0x4008208400000200000020f880004204203ffc0008000ff,
              0xf8200000800801003ff000100007f88000400001ffc400201f10000800003fff
            ],
          freelyPackedNat%[
              0x4028208000000200000820f820004200203ffc8008000ff,
              0xf8080000800001003ff080100007f82000400001ffc000201f04000800003fff
            ],
          freelyPackedNat%[
              0x8100088000000c08c20000f800020280023ffc0010000ff,
              0xf800000c000000013ff000400007f80006000001ffc001001f0000c000003fff
            ],
          freelyPackedNat%[
              0x10400808800000070008000f800200208003ffc0000000ff,
              0xf8400100000080023ff202000007f90040000001ffc808001f20080000003fff
            ],
          freelyPackedNat%[
              0x20010108180040000000000f810000602003ffc4000002ff,
              0xf8070000000040003ff060000007f81800000001ffc100001f03000000003fff
            ],
          freelyPackedNat%[
              0x20080148080c40004000000f800018600003ffc0000000ff,
              0xf8010002000040003ff020000007f80801000001ffc100801f01002000003fff
            ],
          freelyPackedNat%[
              0x40000008200084000000200f840400a00413ffd0080000ff,
              0xf8100000000008083ff100000007f84080000001ffc210001f08100000003fff
            ],
          freelyPackedNat%[
              0x42000008200080002100000f840002a00013ffd0004000ff,
              0xf8100000400000083ff100080007f84000200001ffc200001f08000400003fff
            ],
          freelyPackedNat%[
              0x48000088200080408000000f840000a80013ffd0010000ff,
              0xf8100004000000083ff100000007f84002000001ffc200001f08004000003fff
            ],
          freelyPackedNat%[
              0x20081000c100000000000000fc10000202043ffc4000002ff,
              0xfc060000000000103ff840000007fc1000000001ffe000001f82000000003fff
            ],
          freelyPackedNat%[
              0x20088004c000c00004000000fc00018200043ffc0000000ff,
              0xfc000002000000103ff800000007fc0001000001ffe000801f80002000003fff
            ],
          freelyPackedNat%[
              0x22080010c080040000000000fc00000600043ffc0000000ff,
              0xfc010000000040103ff820000007fc0800000001ffe100001f81000000003fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000000043ff00000001ff80200000011ffc040009f00400000023fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 640 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W640Code (i : Fin 16) : ℕ :=
  (#[865, 819, 910, 920, 918, 1033, 1257, 1463, 1000, 1297, 877, 1045, 1511, 1007, 1469,
          158] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W640L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W640Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W640R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W640Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W640Common :
    candidate27Grouped20254Genus1ColumnBasis1W640.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W640Enough :
    candidate27Grouped20254Genus1ColumnBasis1W640.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W640
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W640C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W640L
    candidate27Grouped20254Genus1ColumnBasis1W640R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 656 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W656 : List ℕ :=
  [freelyPackedNat%[
      0x8000030180080000f802000200807ffc0600001ff,
      0xf8003800000000047ff000000017f80200000009ffc040005f00400000013fff
    ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000000843ff000000017f80200001001ffc040041f00400002003fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000100043ff000000037f80200000003ffc040001f00400000007fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000200043ff000000017f80200000005ffc040003f0040000000bfff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600001ff,
        0xf8003800000400043ff000000217f80200000101ffc040001f00400000203fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200807ffc0600005ff,
        0xf8003800004000043ff000000017f80200000801ffc040001f00400001003fff
      ],
    freelyPackedNat%[
        0x8000030180080001f802000200807ffc0600001ff,
        0xf8003800000000043ff000000057f80200000021ffc040001f00400000043fff
      ],
    freelyPackedNat%[
        0x8000030180080002f802000200807ffc0600001ff,
        0xf8003800000000043ff000002017f80200004001ffc040001f00400008003fff
      ],
    freelyPackedNat%[
        0x8000030180080004f802000200807ffc0600001ff,
        0xf8003800000000043ff000004017f80200010001ffc040001f00400020003fff
      ],
    freelyPackedNat%[
        0x408001003000040040f8000c0200083ffc0020200ff,
        0xf8000060000004403ff000800807f80010000401ffc004021f00020000803fff
      ],
    freelyPackedNat%[
        0x408001003000040048f8000c1200003ffc0020080ff,
        0xf8000060001004003ff000800107f80010000081ffc004001f00020000103fff
      ],
    freelyPackedNat%[
        0x408001003000040140f8000c0200003ffc0020000ff,
        0xf8000061000006003ff000a00007f80010800001ffc004401f00021000003fff
      ],
    freelyPackedNat%[
        0x408001003000041040f8000c0220003ffc0020400ff,
        0xf8000060008004003ff000801007f80010002001ffc004001f00020004003fff
      ],
    freelyPackedNat%[
        0x408001103000040440f8000c0200003ffc0020010ff,
        0xf8000060080004003ff000820007f80010080001ffc004001f00020100003fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000020003ff01000000ff80400000011ffc080009f00800000023fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020100bffc3800040ff,
        0xf800c000000020007ff010000007f80400000009ffc080005f00800000013fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 656 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W656C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x8000030180080000f802000200807ffc0600001ff,
      0xf8003800000000047ff000000017f80200000009ffc040005f00400000013fff
    ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000000843ff000000017f80200001001ffc040041f00400002003fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000100043ff000000037f80200000003ffc040001f00400000007fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000200043ff000000017f80200000005ffc040003f0040000000bfff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600001ff,
              0xf8003800000400043ff000000217f80200000101ffc040001f00400000203fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200807ffc0600005ff,
              0xf8003800004000043ff000000017f80200000801ffc040001f00400001003fff
            ],
          freelyPackedNat%[
              0x8000030180080001f802000200807ffc0600001ff,
              0xf8003800000000043ff000000057f80200000021ffc040001f00400000043fff
            ],
          freelyPackedNat%[
              0x8000030180080002f802000200807ffc0600001ff,
              0xf8003800000000043ff000002017f80200004001ffc040001f00400008003fff
            ],
          freelyPackedNat%[
              0x8000030180080004f802000200807ffc0600001ff,
              0xf8003800000000043ff000004017f80200010001ffc040001f00400020003fff
            ],
          freelyPackedNat%[
              0x408001003000040040f8000c0200083ffc0020200ff,
              0xf8000060000004403ff000800807f80010000401ffc004021f00020000803fff
            ],
          freelyPackedNat%[
              0x408001003000040048f8000c1200003ffc0020080ff,
              0xf8000060001004003ff000800107f80010000081ffc004001f00020000103fff
            ],
          freelyPackedNat%[
              0x408001003000040140f8000c0200003ffc0020000ff,
              0xf8000061000006003ff000a00007f80010800001ffc004401f00021000003fff
            ],
          freelyPackedNat%[
              0x408001003000041040f8000c0220003ffc0020400ff,
              0xf8000060008004003ff000801007f80010002001ffc004001f00020004003fff
            ],
          freelyPackedNat%[
              0x408001103000040440f8000c0200003ffc0020010ff,
              0xf8000060080004003ff000820007f80010080001ffc004001f00020100003fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000020003ff01000000ff80400000011ffc080009f00800000023fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020100bffc3800040ff,
              0xf800c000000020007ff010000007f80400000009ffc080005f00800000013fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 656 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W656Code (i : Fin 16) : ℕ :=
  (#[116, 494, 32, 74, 326, 452, 200, 578, 662, 405, 279, 951, 531, 783, 159, 117] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W656L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W656Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W656R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W656Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W656Common :
    candidate27Grouped20254Genus1ColumnBasis1W656.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W656Enough :
    candidate27Grouped20254Genus1ColumnBasis1W656.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W656
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W656C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W656L
    candidate27Grouped20254Genus1ColumnBasis1W656R (by decide +kernel)

end Freely290
