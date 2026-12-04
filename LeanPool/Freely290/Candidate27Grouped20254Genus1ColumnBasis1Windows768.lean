/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 768

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 768 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W768 : List ℕ :=
  [freelyPackedNat%[
      0x50082080000002010000a0f800004240203ffc000b008ff,
      0xf8000000860001003ff000110007f80000440001ffc000201f00000880003fff
    ],
    freelyPackedNat%[
        0x14008a08000000270000020f800204200203ffc0008000ff,
        0xf8000100800001023ff002100007f80040400001ffc008201f00080800003fff
      ],
    freelyPackedNat%[
        0x40100008200080800c20000f840020a00033ffd0000000ff,
        0xf8100008000000093ff100400007f84004000001ffc201001f08008000003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210083ffe0000200ff,
        0xfb800000000000403ff400000807fa0000000401ffd000021f40000000803fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200008fb00001210003ffe0000080ff,
        0xfb800000001000003ff400000107fa0000000081ffd000001f40000000103fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200100fb00000210003ffe0000000ff,
        0xfb800001000002003ff400200007fa0000800001ffd000401f40001000003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000201000fb00000230003ffe0000400ff,
        0xfb800000008000003ff400001007fa0000002001ffd000001f40000004003fff
      ],
    freelyPackedNat%[
        0x18004201b000100000200400fb00000210003ffe0000010ff,
        0xfb800000080000003ff400020007fa0000080001ffd000001f40000100003fff
      ],
    freelyPackedNat%[
        0x8000230180090000f802000200807ffc0600021ff,
        0xf8003800300000043ff000040017f80200100001ffc040001f00400200003fff
      ],
    freelyPackedNat%[
        0x8006030180080000f802100200807ffc0640001ff,
        0xf8003880000000043ff001000017f80220000001ffc040001f00440000003fff
      ],
    freelyPackedNat%[
        0x8400030180080000f882000204807ffc0600001ff,
        0xf8203800000800043ff000000017f88200000001ffc440001f10400000003fff
      ],
    freelyPackedNat%[
        0x4008040200000016000f80c00020100bffc3800060ff,
        0xf800c000300020003ff010040007f80400100001ffc080001f00800200003fff
      ],
    freelyPackedNat%[
        0x4008046000000006000f80c10020100bffc3840040ff,
        0xf800c080000020003ff011000007f80420000001ffc080001f00840000003fff
      ],
    freelyPackedNat%[
        0x4008440000000006000f88c00020500bffc3800040ff,
        0xf820c000000820003ff010000007f88400000001ffc480001f10800000003fff
      ],
    freelyPackedNat%[
        0x10408101003000040040f8100c0202003ffc4020002ff,
        0xf8060060000004003ff040800007f81010000001ffc004001f02020000003fff
      ],
    freelyPackedNat%[
        0x20008000030180080800f822000200807ffc8600001ff,
        0xf8083800000000043ff080000017f82200000001ffc040001f04400000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 768 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W768C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x50082080000002010000a0f800004240203ffc000b008ff,
      0xf8000000860001003ff000110007f80000440001ffc000201f00000880003fff
    ],
          freelyPackedNat%[
              0x14008a08000000270000020f800204200203ffc0008000ff,
              0xf8000100800001023ff002100007f80040400001ffc008201f00080800003fff
            ],
          freelyPackedNat%[
              0x40100008200080800c20000f840020a00033ffd0000000ff,
              0xf8100008000000093ff100400007f84004000001ffc201001f08008000003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210083ffe0000200ff,
              0xfb800000000000403ff400000807fa0000000401ffd000021f40000000803fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200008fb00001210003ffe0000080ff,
              0xfb800000001000003ff400000107fa0000000081ffd000001f40000000103fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200100fb00000210003ffe0000000ff,
              0xfb800001000002003ff400200007fa0000800001ffd000401f40001000003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000201000fb00000230003ffe0000400ff,
              0xfb800000008000003ff400001007fa0000002001ffd000001f40000004003fff
            ],
          freelyPackedNat%[
              0x18004201b000100000200400fb00000210003ffe0000010ff,
              0xfb800000080000003ff400020007fa0000080001ffd000001f40000100003fff
            ],
          freelyPackedNat%[
              0x8000230180090000f802000200807ffc0600021ff,
              0xf8003800300000043ff000040017f80200100001ffc040001f00400200003fff
            ],
          freelyPackedNat%[
              0x8006030180080000f802100200807ffc0640001ff,
              0xf8003880000000043ff001000017f80220000001ffc040001f00440000003fff
            ],
          freelyPackedNat%[
              0x8400030180080000f882000204807ffc0600001ff,
              0xf8203800000800043ff000000017f88200000001ffc440001f10400000003fff
            ],
          freelyPackedNat%[
              0x4008040200000016000f80c00020100bffc3800060ff,
              0xf800c000300020003ff010040007f80400100001ffc080001f00800200003fff
            ],
          freelyPackedNat%[
              0x4008046000000006000f80c10020100bffc3840040ff,
              0xf800c080000020003ff011000007f80420000001ffc080001f00840000003fff
            ],
          freelyPackedNat%[
              0x4008440000000006000f88c00020500bffc3800040ff,
              0xf820c000000820003ff010000007f88400000001ffc480001f10800000003fff
            ],
          freelyPackedNat%[
              0x10408101003000040040f8100c0202003ffc4020002ff,
              0xf8060060000004003ff040800007f81010000001ffc004001f02020000003fff
            ],
          freelyPackedNat%[
              0x20008000030180080800f822000200807ffc8600001ff,
              0xf8083800000000043ff080000017f82200000001ffc040001f04400000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 768 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W768Code (i : Fin 16) : ℕ :=
  (#[735, 911, 1087, 418, 292, 964, 544, 796, 830, 1208, 1382, 831, 1209, 1424, 1169,
          1380] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W768L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W768Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W768R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W768Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W768Common :
    candidate27Grouped20254Genus1ColumnBasis1W768.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W768Enough :
    candidate27Grouped20254Genus1ColumnBasis1W768.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W768
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W768C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W768L
    candidate27Grouped20254Genus1ColumnBasis1W768R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 784 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W784 : List ℕ :=
  [freelyPackedNat%[
      0x24008040000000006800f82c00020100bffcb800040ff,
      0xf808c000000020003ff090000007f82400000001ffc080001f04800000003fff
    ],
    freelyPackedNat%[
        0x80448001c03004040040f8000d8200003ffc0020000ff,
        0xf8000062000004003ff000800007f80011000001ffc004801f00022000003fff
      ],
    freelyPackedNat%[
        0x20102803800c000000200f801c00200403ffc0180000ff,
        0xf8000600000018003ff00c000007f80180000001ffc030001f00300000003fff
      ],
    freelyPackedNat%[
        0x2201028038008002100000f801802200003ffc0104000ff,
        0xf8000600400010003ff00c080007f80100200001ffc020001f00200400003fff
      ],
    freelyPackedNat%[
        0x4108208000000a00c20020f800024200223ffc0008000ff,
        0xf8000008800001013ff000500007f80004400001ffc001201f00008800003fff
      ],
    freelyPackedNat%[
        0x82010a8038008408000000f801800280003ffc0110000ff,
        0xf8000604000010003ff00c000007f80102000001ffc020001f00204000003fff
      ],
    freelyPackedNat%[
        0x20000508081043000040040f8000c0600003ffc0020000ff,
        0xf8010060000044003ff020800007f80810000001ffc104001f01020000003fff
      ],
    freelyPackedNat%[
        0x44008208200080200000020f840004a00213ffd0008000ff,
        0xf8100000800001083ff100100007f84000400001ffc200201f08000800003fff
      ],
    freelyPackedNat%[
        0x18004201b000200000210000fb00000210003ffe0000020ff,
        0xfb800000300000003ff400040007fa0000100001ffd000001f40000200003fff
      ],
    freelyPackedNat%[
        0x18004201b006000000200000fb00100210003ffe0040000ff,
        0xfb800080000000003ff401000007fa0020000001ffd000001f40040000003fff
      ],
    freelyPackedNat%[
        0x18004201b400000000200000fb80000214003ffe0000000ff,
        0xfba00000000800003ff400000007fa8000000001ffd400001f50000000003fff
      ],
    freelyPackedNat%[
        0x18006201b000000000200800fb20000210003ffe8000000ff,
        0xfb880000000000003ff480000007fa2000000001ffd000001f44000000003fff
      ],
    freelyPackedNat%[
        0x20080040c001003000040040fc000c0200043ffc0020000ff,
        0xfc000060000004103ff800800007fc0010000001ffe004001f80020000003fff
      ],
    freelyPackedNat%[
        0x8000034180080200f802400200c07ffc0680001ff,
        0xf8003800000008043ff000000017f80280000001ffc050001f00500000003fff
      ],
    freelyPackedNat%[
        0x4008040004000006200f80c40020140bffc3880040ff,
        0xf800c000000028003ff010000007f80480000001ffc090001f00900000003fff
      ],
    freelyPackedNat%[
        0x601028838008000008000f801800208003ffc0100000ff,
        0xf8400600000090003ff20c000007f90100000001ffc820001f20200000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 784 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W784C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x24008040000000006800f82c00020100bffcb800040ff,
      0xf808c000000020003ff090000007f82400000001ffc080001f04800000003fff
    ],
          freelyPackedNat%[
              0x80448001c03004040040f8000d8200003ffc0020000ff,
              0xf8000062000004003ff000800007f80011000001ffc004801f00022000003fff
            ],
          freelyPackedNat%[
              0x20102803800c000000200f801c00200403ffc0180000ff,
              0xf8000600000018003ff00c000007f80180000001ffc030001f00300000003fff
            ],
          freelyPackedNat%[
              0x2201028038008002100000f801802200003ffc0104000ff,
              0xf8000600400010003ff00c080007f80100200001ffc020001f00200400003fff
            ],
          freelyPackedNat%[
              0x4108208000000a00c20020f800024200223ffc0008000ff,
              0xf8000008800001013ff000500007f80004400001ffc001201f00008800003fff
            ],
          freelyPackedNat%[
              0x82010a8038008408000000f801800280003ffc0110000ff,
              0xf8000604000010003ff00c000007f80102000001ffc020001f00204000003fff
            ],
          freelyPackedNat%[
              0x20000508081043000040040f8000c0600003ffc0020000ff,
              0xf8010060000044003ff020800007f80810000001ffc104001f01020000003fff
            ],
          freelyPackedNat%[
              0x44008208200080200000020f840004a00213ffd0008000ff,
              0xf8100000800001083ff100100007f84000400001ffc200201f08000800003fff
            ],
          freelyPackedNat%[
              0x18004201b000200000210000fb00000210003ffe0000020ff,
              0xfb800000300000003ff400040007fa0000100001ffd000001f40000200003fff
            ],
          freelyPackedNat%[
              0x18004201b006000000200000fb00100210003ffe0040000ff,
              0xfb800080000000003ff401000007fa0020000001ffd000001f40040000003fff
            ],
          freelyPackedNat%[
              0x18004201b400000000200000fb80000214003ffe0000000ff,
              0xfba00000000800003ff400000007fa8000000001ffd400001f50000000003fff
            ],
          freelyPackedNat%[
              0x18006201b000000000200800fb20000210003ffe8000000ff,
              0xfb880000000000003ff480000007fa2000000001ffd000001f44000000003fff
            ],
          freelyPackedNat%[
              0x20080040c001003000040040fc000c0200043ffc0020000ff,
              0xfc000060000004103ff800800007fc0010000001ffe004001f80020000003fff
            ],
          freelyPackedNat%[
              0x8000034180080200f802400200c07ffc0680001ff,
              0xf8003800000008043ff000000017f80280000001ffc050001f00500000003fff
            ],
          freelyPackedNat%[
              0x4008040004000006200f80c40020140bffc3880040ff,
              0xf800c000000028003ff010000007f80480000001ffc090001f00900000003fff
            ],
          freelyPackedNat%[
              0x601028838008000008000f801800208003ffc0100000ff,
              0xf8400600000090003ff20c000007f90100000001ffc820001f20200000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 784 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W784Code (i : Fin 16) : ℕ :=
  (#[1422, 993, 1291, 871, 907, 1039, 1168, 919, 838, 1216, 1636, 1552, 1175, 1292, 1293,
          1341] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W784L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W784Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W784R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W784Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W784Common :
    candidate27Grouped20254Genus1ColumnBasis1W784.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W784Enough :
    candidate27Grouped20254Genus1ColumnBasis1W784.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W784
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W784C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W784L
    candidate27Grouped20254Genus1ColumnBasis1W784R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 800 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W800 : List ℕ :=
  [freelyPackedNat%[
      0x10004080010030010400c0f8000c0240003ffc0023008ff,
      0xf8000060060004003ff000810007f80010040001ffc004001f00020080003fff
    ],
    freelyPackedNat%[
        0x2000008000030182180000f802002200807ffc0604001ff,
        0xf8003800400000043ff000080017f80200200001ffc040001f00400400003fff
      ],
    freelyPackedNat%[
        0x2004008040000002106000f80c00220100bffc3804040ff,
        0xf800c000400020003ff010080007f80400200001ffc080001f00800400003fff
      ],
    freelyPackedNat%[
        0x8000088000030588080000f802000280807ffc0610001ff,
        0xf8003804000000043ff000000017f80202000001ffc040001f00404000003fff
      ],
    freelyPackedNat%[
        0x8004088040000408006000f80c00028100bffc3810040ff,
        0xf800c004000020003ff010000007f80402000001ffc080001f00804000003fff
      ],
    freelyPackedNat%[
        0x10000c08001003070040040f8002c0200003ffc0020000ff,
        0xf8000160000004023ff002800007f80050000001ffc00c001f000a0000003fff
      ],
    freelyPackedNat%[
        0x18004201b000004000200200fb00400210403ffe0080000ff,
        0xfb800000000008003ff400000007fa0080000001ffd010001f40100000003fff
      ],
    freelyPackedNat%[
        0x18204201b000000002300000fb00002210003ffe0004000ff,
        0xfb800000400000003ff400080007fa0000200001ffd000001f40000400003fff
      ],
    freelyPackedNat%[
        0x18804209b000000408200000fb00000290003ffe0010000ff,
        0xfb800004000000003ff400000007fa0002000001ffd000001f40004000003fff
      ],
    freelyPackedNat%[
        0x100408001003800c60040f8000e0200023ffc0020000ff,
        0xf8000068000004013ff000c00007f80014000001ffc005001f00028000003fff
      ],
    freelyPackedNat%[
        0x211028138008000000000f811800202003ffc4100002ff,
        0xf8060600000010003ff04c000007f81100000001ffc020001f02200000003fff
      ],
    freelyPackedNat%[
        0x281068038c08004000000f801818200003ffc0100000ff,
        0xf8000602000010003ff00c000007f80101000001ffc020801f00202000003fff
      ],
    freelyPackedNat%[
        0x400008800030180088000f802000208807ffc0600001ff,
        0xf8403800000080043ff200000017f90200000001ffc840001f20400000003fff
      ],
    freelyPackedNat%[
        0x40400884000000000e000f80c00020900bffc3800040ff,
        0xf840c0000000a0003ff210000007f90400000001ffc880001f20800000003fff
      ],
    freelyPackedNat%[
        0x202011280b8048000000000f801800600003ffc0100000ff,
        0xf8010600000050003ff02c000007f80900000001ffc120001f01200000003fff
      ],
    freelyPackedNat%[
        0x40000408201083000040040f8400c0a00013ffd0020000ff,
        0xf8100060000004083ff100800007f84010000001ffc204001f08020000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 800 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W800C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x10004080010030010400c0f8000c0240003ffc0023008ff,
      0xf8000060060004003ff000810007f80010040001ffc004001f00020080003fff
    ],
          freelyPackedNat%[
              0x2000008000030182180000f802002200807ffc0604001ff,
              0xf8003800400000043ff000080017f80200200001ffc040001f00400400003fff
            ],
          freelyPackedNat%[
              0x2004008040000002106000f80c00220100bffc3804040ff,
              0xf800c000400020003ff010080007f80400200001ffc080001f00800400003fff
            ],
          freelyPackedNat%[
              0x8000088000030588080000f802000280807ffc0610001ff,
              0xf8003804000000043ff000000017f80202000001ffc040001f00404000003fff
            ],
          freelyPackedNat%[
              0x8004088040000408006000f80c00028100bffc3810040ff,
              0xf800c004000020003ff010000007f80402000001ffc080001f00804000003fff
            ],
          freelyPackedNat%[
              0x10000c08001003070040040f8002c0200003ffc0020000ff,
              0xf8000160000004023ff002800007f80050000001ffc00c001f000a0000003fff
            ],
          freelyPackedNat%[
              0x18004201b000004000200200fb00400210403ffe0080000ff,
              0xfb800000000008003ff400000007fa0080000001ffd010001f40100000003fff
            ],
          freelyPackedNat%[
              0x18204201b000000002300000fb00002210003ffe0004000ff,
              0xfb800000400000003ff400080007fa0000200001ffd000001f40000400003fff
            ],
          freelyPackedNat%[
              0x18804209b000000408200000fb00000290003ffe0010000ff,
              0xfb800004000000003ff400000007fa0002000001ffd000001f40004000003fff
            ],
          freelyPackedNat%[
              0x100408001003800c60040f8000e0200023ffc0020000ff,
              0xf8000068000004013ff000c00007f80014000001ffc005001f00028000003fff
            ],
          freelyPackedNat%[
              0x211028138008000000000f811800202003ffc4100002ff,
              0xf8060600000010003ff04c000007f81100000001ffc020001f02200000003fff
            ],
          freelyPackedNat%[
              0x281068038c08004000000f801818200003ffc0100000ff,
              0xf8000602000010003ff00c000007f80101000001ffc020801f00202000003fff
            ],
          freelyPackedNat%[
              0x400008800030180088000f802000208807ffc0600001ff,
              0xf8403800000080043ff200000017f90200000001ffc840001f20400000003fff
            ],
          freelyPackedNat%[
              0x40400884000000000e000f80c00020900bffc3800040ff,
              0xf840c0000000a0003ff210000007f90400000001ffc880001f20800000003fff
            ],
          freelyPackedNat%[
              0x202011280b8048000000000f801800600003ffc0100000ff,
              0xf8010600000050003ff02c000007f80900000001ffc120001f01200000003fff
            ],
          freelyPackedNat%[
              0x40000408201083000040040f8400c0a00013ffd0020000ff,
              0xf8100060000004083ff100800007f84010000001ffc204001f08020000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 800 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W800Code (i : Fin 16) : ℕ :=
  (#[741, 872, 873, 1040, 1041, 1163, 1300, 880, 1048, 1077, 1337, 997, 1383, 1425, 1336,
          1171] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W800L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W800Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W800R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W800Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W800Common :
    candidate27Grouped20254Genus1ColumnBasis1W800.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W800Enough :
    candidate27Grouped20254Genus1ColumnBasis1W800.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W800
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W800C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W800L
    candidate27Grouped20254Genus1ColumnBasis1W800R (by decide +kernel)

end Freely290
