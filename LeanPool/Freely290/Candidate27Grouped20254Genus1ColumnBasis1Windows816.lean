/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 816

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 816 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W816 : List ℕ :=
  [freelyPackedNat%[
      0x18044201b800000000208000fb00000218003ffe0000000ff,
      0xfbc00000000080003ff600000007fb0000000001ffd800001f60000000003fff
    ],
    freelyPackedNat%[
        0x200a0102c038008000000000fc01800200043ffc0100000ff,
        0xfc000600000010103ff80c000007fc0100000001ffe020001f80200000003fff
      ],
    freelyPackedNat%[
        0x10008100030180080000f812000202807ffc4600003ff,
        0xf8063800000000043ff040000017f81200000001ffc040001f02400000003fff
      ],
    freelyPackedNat%[
        0x14008140000000006000f81c00020300bffc7800042ff,
        0xf806c000000020003ff050000007f81400000001ffc080001f02800000003fff
      ],
    freelyPackedNat%[
        0x80048000c30184080000f802018200807ffc0600001ff,
        0xf8003802000000043ff000000017f80201000001ffc040801f00402000003fff
      ],
    freelyPackedNat%[
        0x84048040c00004006000f80c01820100bffc3800040ff,
        0xf800c002000020003ff010000007f80401000001ffc080801f00802000003fff
      ],
    freelyPackedNat%[
        0x1201028038008001000080f801800240003ffc0103008ff,
        0xf8000600060010003ff00c010007f80100040001ffc020001f00200080003fff
      ],
    freelyPackedNat%[
        0x4008608001003200040060f8000c4200203ffc0028000ff,
        0xf8000060800005003ff000900007f80010400001ffc004201f00020800003fff
      ],
    freelyPackedNat%[
        0x10201828038008070000000f801a00200003ffc0100000ff,
        0xf8000700000010023ff00e000007f80140000001ffc028001f00280000003fff
      ],
    freelyPackedNat%[
        0x20000108080070180080000f802000600807ffc0600001ff,
        0xf8013800000040043ff020000017f80a00000001ffc140001f01400000003fff
      ],
    freelyPackedNat%[
        0x200041080c0040000006000f80c00060100bffc3800040ff,
        0xf801c000000060003ff030000007f80c00000001ffc180001f01800000003fff
      ],
    freelyPackedNat%[
        0x18005201b100000000200000fb10000212003ffe4000002ff,
        0xfb860000000000003ff440000007fa1000000001ffd000001f42000000003fff
      ],
    freelyPackedNat%[
        0x1800c205b000c00004200000fb00018210003ffe0000000ff,
        0xfb800002000000003ff400000007fa0001000001ffd000801f40002000003fff
      ],
    freelyPackedNat%[
        0x1a004211b080040000200000fb00000610003ffe0000000ff,
        0xfb810000000040003ff420000007fa0800000001ffd100001f41000000003fff
      ],
    freelyPackedNat%[
        0x20080000c000030180080000fc02000200847ffc0600001ff,
        0xfc003800000000143ff800000017fc0200000001ffe040001f80400000003fff
      ],
    freelyPackedNat%[
        0x20080400c040000000006000fc0c00020104bffc3800040ff,
        0xfc00c000000020103ff810000007fc0400000001ffe080001f80800000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 816 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W816C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x18044201b800000000208000fb00000218003ffe0000000ff,
      0xfbc00000000080003ff600000007fb0000000001ffd800001f60000000003fff
    ],
          freelyPackedNat%[
              0x200a0102c038008000000000fc01800200043ffc0100000ff,
              0xfc000600000010103ff80c000007fc0100000001ffe020001f80200000003fff
            ],
          freelyPackedNat%[
              0x10008100030180080000f812000202807ffc4600003ff,
              0xf8063800000000043ff040000017f81200000001ffc040001f02400000003fff
            ],
          freelyPackedNat%[
              0x14008140000000006000f81c00020300bffc7800042ff,
              0xf806c000000020003ff050000007f81400000001ffc080001f02800000003fff
            ],
          freelyPackedNat%[
              0x80048000c30184080000f802018200807ffc0600001ff,
              0xf8003802000000043ff000000017f80201000001ffc040801f00402000003fff
            ],
          freelyPackedNat%[
              0x84048040c00004006000f80c01820100bffc3800040ff,
              0xf800c002000020003ff010000007f80401000001ffc080801f00802000003fff
            ],
          freelyPackedNat%[
              0x1201028038008001000080f801800240003ffc0103008ff,
              0xf8000600060010003ff00c010007f80100040001ffc020001f00200080003fff
            ],
          freelyPackedNat%[
              0x4008608001003200040060f8000c4200203ffc0028000ff,
              0xf8000060800005003ff000900007f80010400001ffc004201f00020800003fff
            ],
          freelyPackedNat%[
              0x10201828038008070000000f801a00200003ffc0100000ff,
              0xf8000700000010023ff00e000007f80140000001ffc028001f00280000003fff
            ],
          freelyPackedNat%[
              0x20000108080070180080000f802000600807ffc0600001ff,
              0xf8013800000040043ff020000017f80a00000001ffc140001f01400000003fff
            ],
          freelyPackedNat%[
              0x200041080c0040000006000f80c00060100bffc3800040ff,
              0xf801c000000060003ff030000007f80c00000001ffc180001f01800000003fff
            ],
          freelyPackedNat%[
              0x18005201b100000000200000fb10000212003ffe4000002ff,
              0xfb860000000000003ff440000007fa1000000001ffd000001f42000000003fff
            ],
          freelyPackedNat%[
              0x1800c205b000c00004200000fb00018210003ffe0000000ff,
              0xfb800002000000003ff400000007fa0001000001ffd000801f40002000003fff
            ],
          freelyPackedNat%[
              0x1a004211b080040000200000fb00000610003ffe0000000ff,
              0xfb810000000040003ff420000007fa0800000001ffd100001f41000000003fff
            ],
          freelyPackedNat%[
              0x20080000c000030180080000fc02000200847ffc0600001ff,
              0xfc003800000000143ff800000017fc0200000001ffe040001f80400000003fff
            ],
          freelyPackedNat%[
              0x20080400c040000000006000fc0c00020104bffc3800040ff,
              0xfc00c000000020103ff810000007fc0400000001ffe080001f80800000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 816 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W816Code (i : Fin 16) : ℕ :=
  (#[1678, 1343, 1379, 1421, 998, 999, 745, 909, 1249, 1378, 1420, 1510, 1006, 1468, 1385,
          1427] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W816L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W816Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W816R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W816Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W816Common :
    candidate27Grouped20254Genus1ColumnBasis1W816.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W816Enough :
    candidate27Grouped20254Genus1ColumnBasis1W816.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W816
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W816C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W816L
    candidate27Grouped20254Genus1ColumnBasis1W816R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 832 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W832 : List ℕ :=
  [freelyPackedNat%[
      0x38084201f000000000200000ff00000210043ffe0000000ff,
      0xff800000000000103ffc00000007fe0000000001fff000001fc0000000003fff
    ],
    freelyPackedNat%[
        0x301028038008800c20000f801820200023ffc0100000ff,
        0xf8000608000010013ff00c400007f80104000001ffc021001f00208000003fff
      ],
    freelyPackedNat%[
        0x1000008000030181080080f802000240807ffc0603009ff,
        0xf8003800060000043ff000010017f80200040001ffc040001f00400080003fff
      ],
    freelyPackedNat%[
        0x1004008040000001006080f80c00024100bffc3803048ff,
        0xf800c000060020003ff010010007f80400040001ffc080001f00800080003fff
      ],
    freelyPackedNat%[
        0x100008080000301f0080000f802200200807ffc0600001ff,
        0xf8003900000000063ff002000017f80240000001ffc048001f00480000003fff
      ],
    freelyPackedNat%[
        0x10004808040000070006000f80c20020100bffc3800040ff,
        0xf800c100000020023ff012000007f80440000001ffc088001f00880000003fff
      ],
    freelyPackedNat%[
        0x40201028238088000000000f841800a00013ffd0100000ff,
        0xf8100600000010083ff10c000007f84100000001ffc220001f08200000003fff
      ],
    freelyPackedNat%[
        0x18104201b000000001200080fb00000250003ffe0003008ff,
        0xfb800000060000003ff400010007fa0000040001ffd000001f40000080003fff
      ],
    freelyPackedNat%[
        0x19004281b000000070200000fb00200210003ffe0000000ff,
        0xfb800100000000023ff402000007fa0040000001ffd008001f40080000003fff
      ],
    freelyPackedNat%[
        0x100008000030980ca0000f802020200827ffc0600001ff,
        0xf8003808000000053ff000400017f80204000001ffc041001f00408000003fff
      ],
    freelyPackedNat%[
        0x104008040000800c26000f80c02020102bffc3800040ff,
        0xf800c008000020013ff010400007f80404000001ffc081001f00808000003fff
      ],
    freelyPackedNat%[
        0x4209228038008200000020f801804200203ffc0108000ff,
        0xf8000600800011003ff00c100007f80100400001ffc020201f00200800003fff
      ],
    freelyPackedNat%[
        0x400000082000b0180080000f842000a00817ffd0600001ff,
        0xf81038000000000c3ff100000017f84200000001ffc240001f08400000003fff
      ],
    freelyPackedNat%[
        0x40004008240080000006000f84c000a0101bffd3800040ff,
        0xf810c000000020083ff110000007f84400000001ffc280001f08800000003fff
      ],
    freelyPackedNat%[
        0x18014201b000000800e20000fb00020210023ffe0000000ff,
        0xfb800008000000013ff400400007fa0004000001ffd001001f40008000003fff
      ],
    freelyPackedNat%[
        0x1c004201b200080000200000fb40000a10013fff0000000ff,
        0xfb900000000000083ff500000007fa4000000001ffd200001f48000000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 832 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W832C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x38084201f000000000200000ff00000210043ffe0000000ff,
      0xff800000000000103ffc00000007fe0000000001fff000001fc0000000003fff
    ],
          freelyPackedNat%[
              0x301028038008800c20000f801820200023ffc0100000ff,
              0xf8000608000010013ff00c400007f80104000001ffc021001f00208000003fff
            ],
          freelyPackedNat%[
              0x1000008000030181080080f802000240807ffc0603009ff,
              0xf8003800060000043ff000010017f80200040001ffc040001f00400080003fff
            ],
          freelyPackedNat%[
              0x1004008040000001006080f80c00024100bffc3803048ff,
              0xf800c000060020003ff010010007f80400040001ffc080001f00800080003fff
            ],
          freelyPackedNat%[
              0x100008080000301f0080000f802200200807ffc0600001ff,
              0xf8003900000000063ff002000017f80240000001ffc048001f00480000003fff
            ],
          freelyPackedNat%[
              0x10004808040000070006000f80c20020100bffc3800040ff,
              0xf800c100000020023ff012000007f80440000001ffc088001f00880000003fff
            ],
          freelyPackedNat%[
              0x40201028238088000000000f841800a00013ffd0100000ff,
              0xf8100600000010083ff10c000007f84100000001ffc220001f08200000003fff
            ],
          freelyPackedNat%[
              0x18104201b000000001200080fb00000250003ffe0003008ff,
              0xfb800000060000003ff400010007fa0000040001ffd000001f40000080003fff
            ],
          freelyPackedNat%[
              0x19004281b000000070200000fb00200210003ffe0000000ff,
              0xfb800100000000023ff402000007fa0040000001ffd008001f40080000003fff
            ],
          freelyPackedNat%[
              0x100008000030980ca0000f802020200827ffc0600001ff,
              0xf8003808000000053ff000400017f80204000001ffc041001f00408000003fff
            ],
          freelyPackedNat%[
              0x104008040000800c26000f80c02020102bffc3800040ff,
              0xf800c008000020013ff010400007f80404000001ffc081001f00808000003fff
            ],
          freelyPackedNat%[
              0x4209228038008200000020f801804200203ffc0108000ff,
              0xf8000600800011003ff00c100007f80100400001ffc020201f00200800003fff
            ],
          freelyPackedNat%[
              0x400000082000b0180080000f842000a00817ffd0600001ff,
              0xf81038000000000c3ff100000017f84200000001ffc240001f08400000003fff
            ],
          freelyPackedNat%[
              0x40004008240080000006000f84c000a0101bffd3800040ff,
              0xf810c000000020083ff110000007f84400000001ffc280001f08800000003fff
            ],
          freelyPackedNat%[
              0x18014201b000000800e20000fb00020210023ffe0000000ff,
              0xfb800008000000013ff400400007fa0004000001ffd001001f40008000003fff
            ],
          freelyPackedNat%[
              0x1c004201b200080000200000fb40000a10013fff0000000ff,
              0xfb900000000000083ff500000007fa4000000001ffd200001f48000000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 832 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W832Code (i : Fin 16) : ℕ :=
  (#[1721, 1081, 746, 747, 1250, 1251, 1339, 754, 1258, 1082, 1083, 913, 1381, 1423, 1090,
          1594] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W832L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W832Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W832R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W832Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W832Common :
    candidate27Grouped20254Genus1ColumnBasis1W832.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W832Enough :
    candidate27Grouped20254Genus1ColumnBasis1W832.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W832
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W832C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W832L
    candidate27Grouped20254Genus1ColumnBasis1W832R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 848 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W848 : List ℕ :=
  [freelyPackedNat%[
      0x4008208000030380080020f802004200a07ffc0608001ff,
      0xf8003800800001043ff000100017f80200400001ffc040201f00400800003fff
    ],
    freelyPackedNat%[
        0x400c208040000200006020f80c00420120bffc3808040ff,
        0xf800c000800021003ff010100007f80400400001ffc080201f00800800003fff
      ],
    freelyPackedNat%[
        0x18404a21b000000200200020fb00004210203ffe0008000ff,
        0xfb800000800001003ff400100007fa0000400001ffd000201f40000800003fff
      ],
    freelyPackedNat%[
        0x20142803900b000040040f8018c0200003ffc0120000ff,
        0xf8000660000014003ff00c800007f80110000001ffc024001f00220000003fff
      ],
    freelyPackedNat%[
        0x4080010331800c0040f8020c0200807ffc0620001ff,
        0xf8003860000004043ff000800017f80210000001ffc044001f00420000003fff
      ],
    freelyPackedNat%[
        0x4408041003000046040f80c0c020100bffc3820040ff,
        0xf800c060000024003ff010800007f80410000001ffc084001f00820000003fff
      ],
    freelyPackedNat%[
        0x18004241b001003000240040fb000c0210003ffe0020000ff,
        0xfb800060000004003ff400800007fa0010000001ffd004001f40020000003fff
      ],
    freelyPackedNat%[
        0x201028038038180080000f803800200807ffc0700001ff,
        0xf8003e00000010043ff00c000017f80300000001ffc060001f00600000003fff
      ],
    freelyPackedNat%[
        0x205028078008000006000f80d80020100bffc3900040ff,
        0xf800c600000030003ff01c000007f80500000001ffc0a0001f00a00000003fff
      ],
    freelyPackedNat%[
        0x18024303b038008000200000fb01800210003ffe0100000ff,
        0xfb800600000010003ff40c000007fa0100000001ffd020001f40200000003fff
      ],
    freelyPackedNat%[
        0x4008040030180086000f80e00020180fffc3e00041ff,
        0xf800f800000020043ff010000017f80600000001ffc0c0001f00c00000003fff
      ],
    freelyPackedNat%[
        0x18004201b000030180280000fb02000210807ffe0600001ff,
        0xfb803800000000043ff400000017fa0200000001ffd040001f40400000003fff
      ],
    freelyPackedNat%[
        0x18004601b040000000206000fb0c00021100bffe3800040ff,
        0xfb80c000000020003ff410000007fa0400000001ffd080001f40800000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 848 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W848C (i : Fin 13) : ℕ :=
  (#[freelyPackedNat%[
      0x4008208000030380080020f802004200a07ffc0608001ff,
      0xf8003800800001043ff000100017f80200400001ffc040201f00400800003fff
    ],
          freelyPackedNat%[
              0x400c208040000200006020f80c00420120bffc3808040ff,
              0xf800c000800021003ff010100007f80400400001ffc080201f00800800003fff
            ],
          freelyPackedNat%[
              0x18404a21b000000200200020fb00004210203ffe0008000ff,
              0xfb800000800001003ff400100007fa0000400001ffd000201f40000800003fff
            ],
          freelyPackedNat%[
              0x20142803900b000040040f8018c0200003ffc0120000ff,
              0xf8000660000014003ff00c800007f80110000001ffc024001f00220000003fff
            ],
          freelyPackedNat%[
              0x4080010331800c0040f8020c0200807ffc0620001ff,
              0xf8003860000004043ff000800017f80210000001ffc044001f00420000003fff
            ],
          freelyPackedNat%[
              0x4408041003000046040f80c0c020100bffc3820040ff,
              0xf800c060000024003ff010800007f80410000001ffc084001f00820000003fff
            ],
          freelyPackedNat%[
              0x18004241b001003000240040fb000c0210003ffe0020000ff,
              0xfb800060000004003ff400800007fa0010000001ffd004001f40020000003fff
            ],
          freelyPackedNat%[
              0x201028038038180080000f803800200807ffc0700001ff,
              0xf8003e00000010043ff00c000017f80300000001ffc060001f00600000003fff
            ],
          freelyPackedNat%[
              0x205028078008000006000f80d80020100bffc3900040ff,
              0xf800c600000030003ff01c000007f80500000001ffc0a0001f00a00000003fff
            ],
          freelyPackedNat%[
              0x18024303b038008000200000fb01800210003ffe0100000ff,
              0xfb800600000010003ff40c000007fa0100000001ffd020001f40200000003fff
            ],
          freelyPackedNat%[
              0x4008040030180086000f80e00020180fffc3e00041ff,
              0xf800f800000020043ff010000017f80600000001ffc0c0001f00c00000003fff
            ],
          freelyPackedNat%[
              0x18004201b000030180280000fb02000210807ffe0600001ff,
              0xfb803800000000043ff400000017fa0200000001ffd040001f40400000003fff
            ],
          freelyPackedNat%[
              0x18004601b040000000206000fb0c00021100bffe3800040ff,
              0xfb80c000000020003ff410000007fa0400000001ffd080001f40800000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 848 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W848Code (i : Fin 13) : ℕ :=
  (#[914, 915, 922, 1165, 1166, 1167, 1174, 1334, 1335, 1342, 1377, 1384, 1426] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W848L (i : Fin 13) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W848Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W848R (i : Fin 13) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W848Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W848Common :
    candidate27Grouped20254Genus1ColumnBasis1W848.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W848Enough :
    candidate27Grouped20254Genus1ColumnBasis1W848.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W848
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W848C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W848L
    candidate27Grouped20254Genus1ColumnBasis1W848R (by decide +kernel)

end Freely290
