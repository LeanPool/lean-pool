/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

meta import LeanPool.Freely290.PackedNumeral

public import LeanPool.Freely290.Candidate27Grouped20254Genus1ColumnBasis1

/-! # Candidate 27 grouped 20254 genus 1 column basis 1 windows 720

Finite checks and representation data for escalation candidate 27.
-/

@[expose] public section
namespace Freely290

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 720 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W720 : List ℕ :=
  [freelyPackedNat%[
      0x4408208800000200008020f800004208203ffc0008000ff,
      0xf8400000800081003ff200100007f90000400001ffc800201f20000800003fff
    ],
    freelyPackedNat%[
        0x11000808000000071000080f800200240003ffc0003008ff,
        0xf8000100060000023ff002010007f80040040001ffc008001f00080080003fff
      ],
    freelyPackedNat%[
        0x20100108080040800c20000f800020600023ffc0000000ff,
        0xf8010008000040013ff020400007f80804000001ffc101001f01008000003fff
      ],
    freelyPackedNat%[
        0x40010008300080000000000f850000a02013ffd4000002ff,
        0xf8160000000000083ff140000007f85000000001ffc200001f0a000000003fff
      ],
    freelyPackedNat%[
        0x40080048200c80004000000f840018a00013ffd0000000ff,
        0xf8100002000000083ff100000007f84001000001ffc200801f08002000003fff
      ],
    freelyPackedNat%[
        0x600001082800c0000000000f840000e00013ffd0000000ff,
        0xf8110000000040083ff120000007f84800000001ffc300001f09000000003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb80000000000000bff400008007fa0000020001ffd000101f40000040003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000000ff,
        0xfb800000000000203ff400000087fa0000000041ffd000011f40000000083fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210003ffe0000100ff,
        0xfb800000002000003ff400000407fa0000000201ffd000001f40000000403fff
      ],
    freelyPackedNat%[
        0x20090000c000000800c20000fc00020200063ffc0000000ff,
        0xfc000008000000113ff800400007fc0004000001ffe001001f80008000003fff
      ],
    freelyPackedNat%[
        0x24080000c200080000000000fc40000a00053ffd0000000ff,
        0xfc100000000000183ff900000007fc4000000001ffe200001f88000000003fff
      ],
    freelyPackedNat%[
        0x8000030180080000f802000200907ffc0600801ff,
        0xf8003800010000043ff000000017f80200008001ffc040081f00400010003fff
      ],
    freelyPackedNat%[
        0x8000030180080010f802000300807ffc0600001ff,
        0xf8003810000000043ff000000017f80208000001ffc042001f00410000003fff
      ],
    freelyPackedNat%[
        0x408001007000040240f8004c0200403ffc00a0000ff,
        0xf800006000000c003ff000800007f80090000001ffc014001f00120000003fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020110bffc3800840ff,
        0xf800c000010020003ff010000007f80400008001ffc080081f00800010003fff
      ],
    freelyPackedNat%[
        0x4008040000000006010f80c00030100bffc3800040ff,
        0xf800c010000020003ff010000007f80408000001ffc082001f00810000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 720 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W720C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x4408208800000200008020f800004208203ffc0008000ff,
      0xf8400000800081003ff200100007f90000400001ffc800201f20000800003fff
    ],
          freelyPackedNat%[
              0x11000808000000071000080f800200240003ffc0003008ff,
              0xf8000100060000023ff002010007f80040040001ffc008001f00080080003fff
            ],
          freelyPackedNat%[
              0x20100108080040800c20000f800020600023ffc0000000ff,
              0xf8010008000040013ff020400007f80804000001ffc101001f01008000003fff
            ],
          freelyPackedNat%[
              0x40010008300080000000000f850000a02013ffd4000002ff,
              0xf8160000000000083ff140000007f85000000001ffc200001f0a000000003fff
            ],
          freelyPackedNat%[
              0x40080048200c80004000000f840018a00013ffd0000000ff,
              0xf8100002000000083ff100000007f84001000001ffc200801f08002000003fff
            ],
          freelyPackedNat%[
              0x600001082800c0000000000f840000e00013ffd0000000ff,
              0xf8110000000040083ff120000007f84800000001ffc300001f09000000003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb80000000000000bff400008007fa0000020001ffd000101f40000040003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000000ff,
              0xfb800000000000203ff400000087fa0000000041ffd000011f40000000083fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210003ffe0000100ff,
              0xfb800000002000003ff400000407fa0000000201ffd000001f40000000403fff
            ],
          freelyPackedNat%[
              0x20090000c000000800c20000fc00020200063ffc0000000ff,
              0xfc000008000000113ff800400007fc0004000001ffe001001f80008000003fff
            ],
          freelyPackedNat%[
              0x24080000c200080000000000fc40000a00053ffd0000000ff,
              0xfc100000000000183ff900000007fc4000000001ffe200001f88000000003fff
            ],
          freelyPackedNat%[
              0x8000030180080000f802000200907ffc0600801ff,
              0xf8003800010000043ff000000017f80200008001ffc040081f00400010003fff
            ],
          freelyPackedNat%[
              0x8000030180080010f802000300807ffc0600001ff,
              0xf8003810000000043ff000000017f80208000001ffc042001f00410000003fff
            ],
          freelyPackedNat%[
              0x408001007000040240f8004c0200403ffc00a0000ff,
              0xf800006000000c003ff000800007f80090000001ffc014001f00120000003fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020110bffc3800840ff,
              0xf800c000010020003ff010000007f80400008001ffc080081f00800010003fff
            ],
          freelyPackedNat%[
              0x4008040000000006010f80c00030100bffc3800040ff,
              0xf800c010000020003ff010000007f80408000001ffc082001f00810000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 720 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W720Code (i : Fin 16) : ℕ :=
  (#[921, 743, 1084, 1507, 1003, 1465, 712, 250, 376, 1091, 1595, 620, 1124, 1164, 621,
          1125] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W720L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W720Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W720R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W720Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W720Common :
    candidate27Grouped20254Genus1ColumnBasis1W720.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W720Enough :
    candidate27Grouped20254Genus1ColumnBasis1W720.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W720
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W720C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W720L
    candidate27Grouped20254Genus1ColumnBasis1W720R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 736 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W736 : List ℕ :=
  [freelyPackedNat%[
      0x201028038008000000000f801800200083ffc0100200ff,
      0xf8000600000010403ff00c000807f80100000401ffc020021f00200000803fff
    ],
    freelyPackedNat%[
        0x201028038008000000008f801801200003ffc0100080ff,
        0xf8000600001010003ff00c000107f80100000081ffc020001f00200000103fff
      ],
    freelyPackedNat%[
        0x201028038008000000100f801800200003ffc0100000ff,
        0xf8000601000012003ff00c200007f80100800001ffc020401f00201000003fff
      ],
    freelyPackedNat%[
        0x201028038008000001000f801800220003ffc0100400ff,
        0xf8000600008010003ff00c001007f80100002001ffc020001f00200004003fff
      ],
    freelyPackedNat%[
        0x201028038108000000400f801800200003ffc0100010ff,
        0xf8000600080010003ff00c020007f80100080001ffc020001f00200100003fff
      ],
    freelyPackedNat%[
        0x1100008000000801c20080f800020240023ffc0003008ff,
        0xf8000008060000013ff000410007f80004040001ffc001001f00008080003fff
      ],
    freelyPackedNat%[
        0x2000408001003002140040f8000c2200003ffc0024000ff,
        0xf8000060400004003ff000880007f80010200001ffc004001f00020400003fff
      ],
    freelyPackedNat%[
        0x4018208100000200000020f810004202203ffc4008002ff,
        0xf8060000800001003ff040100007f81000400001ffc000201f02000800003fff
      ],
    freelyPackedNat%[
        0x4088248000c00204000020f80001c200203ffc0008000ff,
        0xf8000002800001003ff000100007f80001400001ffc000a01f00002800003fff
      ],
    freelyPackedNat%[
        0x8000488001003408040040f8000c0280003ffc0030000ff,
        0xf8000064000004003ff000800007f80012000001ffc004001f00024000003fff
      ],
    freelyPackedNat%[
        0x10100808000000870c20000f800220200023ffc0000000ff,
        0xf8000108000000033ff002400007f80044000001ffc009001f00088000003fff
      ],
    freelyPackedNat%[
        0x24008308080040200000020f800004600203ffc0008000ff,
        0xf8010000800041003ff020100007f80800400001ffc100201f01000800003fff
      ],
    freelyPackedNat%[
        0x41000008200080001000080f840000a40013ffd0003008ff,
        0xf8100000060000083ff100010007f84000040001ffc200001f08000080003fff
      ],
    freelyPackedNat%[
        0x50000808200080070000000f840200a00013ffd0000000ff,
        0xf81001000000000a3ff102000007f84040000001ffc208001f08080000003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200000fb00000210103ffe0000800ff,
        0xfb800000010000003ff400000007fa0000008001ffd000081f40000010003fff
      ],
    freelyPackedNat%[
        0x18004201b000000000200010fb00000310003ffe0000000ff,
        0xfb800010000000003ff400000007fa0008000001ffd002001f40010000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 736 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W736C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x201028038008000000000f801800200083ffc0100200ff,
      0xf8000600000010403ff00c000807f80100000401ffc020021f00200000803fff
    ],
          freelyPackedNat%[
              0x201028038008000000008f801801200003ffc0100080ff,
              0xf8000600001010003ff00c000107f80100000081ffc020001f00200000103fff
            ],
          freelyPackedNat%[
              0x201028038008000000100f801800200003ffc0100000ff,
              0xf8000601000012003ff00c200007f80100800001ffc020401f00201000003fff
            ],
          freelyPackedNat%[
              0x201028038008000001000f801800220003ffc0100400ff,
              0xf8000600008010003ff00c001007f80100002001ffc020001f00200004003fff
            ],
          freelyPackedNat%[
              0x201028038108000000400f801800200003ffc0100010ff,
              0xf8000600080010003ff00c020007f80100080001ffc020001f00200100003fff
            ],
          freelyPackedNat%[
              0x1100008000000801c20080f800020240023ffc0003008ff,
              0xf8000008060000013ff000410007f80004040001ffc001001f00008080003fff
            ],
          freelyPackedNat%[
              0x2000408001003002140040f8000c2200003ffc0024000ff,
              0xf8000060400004003ff000880007f80010200001ffc004001f00020400003fff
            ],
          freelyPackedNat%[
              0x4018208100000200000020f810004202203ffc4008002ff,
              0xf8060000800001003ff040100007f81000400001ffc000201f02000800003fff
            ],
          freelyPackedNat%[
              0x4088248000c00204000020f80001c200203ffc0008000ff,
              0xf8000002800001003ff000100007f80001400001ffc000a01f00002800003fff
            ],
          freelyPackedNat%[
              0x8000488001003408040040f8000c0280003ffc0030000ff,
              0xf8000064000004003ff000800007f80012000001ffc004001f00024000003fff
            ],
          freelyPackedNat%[
              0x10100808000000870c20000f800220200023ffc0000000ff,
              0xf8000108000000033ff002400007f80044000001ffc009001f00088000003fff
            ],
          freelyPackedNat%[
              0x24008308080040200000020f800004600203ffc0008000ff,
              0xf8010000800041003ff020100007f80800400001ffc100201f01000800003fff
            ],
          freelyPackedNat%[
              0x41000008200080001000080f840000a40013ffd0003008ff,
              0xf8100000060000083ff100010007f84000040001ffc200001f08000080003fff
            ],
          freelyPackedNat%[
              0x50000808200080070000000f840200a00013ffd0000000ff,
              0xf81001000000000a3ff102000007f84040000001ffc208001f08080000003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200000fb00000210103ffe0000800ff,
              0xfb800000010000003ff400000007fa0000008001ffd000081f40000010003fff
            ],
          freelyPackedNat%[
              0x18004201b000000000200010fb00000310003ffe0000000ff,
              0xfb800010000000003ff400000007fa0008000001ffd002001f40010000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 736 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W736Code (i : Fin 16) : ℕ :=
  (#[409, 283, 955, 535, 787, 739, 867, 917, 905, 1035, 1079, 916, 751, 1255, 628, 1132] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W736L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W736Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W736R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W736Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W736Common :
    candidate27Grouped20254Genus1ColumnBasis1W736.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W736Enough :
    candidate27Grouped20254Genus1ColumnBasis1W736.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W736
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W736C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W736L
    candidate27Grouped20254Genus1ColumnBasis1W736R (by decide +kernel)
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 752 in the
genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W752 : List ℕ :=
  [freelyPackedNat%[
      0x20480820c000000200000020fc00004200243ffc0008000ff,
      0xfc000000800001103ff800100007fc0000400001ffe000201f80000800003fff
    ],
    freelyPackedNat%[
        0x8000030180080000f802000200887ffc0600201ff,
        0xf8003800000000443ff000000817f80200000401ffc040021f00400000803fff
      ],
    freelyPackedNat%[
        0x8000030180080008f802001200807ffc0600081ff,
        0xf8003800001000043ff000000117f80200000081ffc040001f00400000103fff
      ],
    freelyPackedNat%[
        0x8000030180080100f802000200807ffc0600001ff,
        0xf8003801000002043ff000200017f80200800001ffc040401f00401000003fff
      ],
    freelyPackedNat%[
        0x8000030180081000f802000220807ffc0600401ff,
        0xf8003800008000043ff000001017f80200002001ffc040001f00400004003fff
      ],
    freelyPackedNat%[
        0x8000130180080400f802000200807ffc0600011ff,
        0xf8003800080000043ff000020017f80200080001ffc040001f00400100003fff
      ],
    freelyPackedNat%[
        0x4008040000000006000f80c00020108bffc3800240ff,
        0xf800c000000020403ff010000807f80400000401ffc080021f00800000803fff
      ],
    freelyPackedNat%[
        0x4008040000000006008f80c00120100bffc38000c0ff,
        0xf800c000001020003ff010000107f80400000081ffc080001f00800000103fff
      ],
    freelyPackedNat%[
        0x4008040000000006100f80c00020100bffc3800040ff,
        0xf800c001000022003ff010200007f80400800001ffc080401f00801000003fff
      ],
    freelyPackedNat%[
        0x4008040000000007000f80c00022100bffc3800440ff,
        0xf800c000008020003ff010001007f80400002001ffc080001f00800004003fff
      ],
    freelyPackedNat%[
        0x4008040100000006400f80c00020100bffc3800050ff,
        0xf800c000080020003ff010020007f80400080001ffc080001f00800100003fff
      ],
    freelyPackedNat%[
        0x201028038208000010000f801800200003ffc0100020ff,
        0xf8000600300010003ff00c040007f80100100001ffc020001f00200200003fff
      ],
    freelyPackedNat%[
        0x20102803e008000000000f801900200003ffc0140000ff,
        0xf8000680000010003ff00d000007f80120000001ffc020001f00240000003fff
      ],
    freelyPackedNat%[
        0x201028438008000000000f881800204003ffc0100000ff,
        0xf8200600000810003ff00c000007f88100000001ffc420001f10200000003fff
      ],
    freelyPackedNat%[
        0x221028038008000000800f821800200003ffc8100000ff,
        0xf8080600000010003ff08c000007f82100000001ffc020001f04200000003fff
      ],
    freelyPackedNat%[
        0x400408801003000048040f8000c0208003ffc0020000ff,
        0xf8400060000084003ff200800007f90010000001ffc804001f20020000003fff
      ]]
/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 752 c in
the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W752C (i : Fin 16) : ℕ :=
  (#[freelyPackedNat%[
      0x20480820c000000200000020fc00004200243ffc0008000ff,
      0xfc000000800001103ff800100007fc0000400001ffe000201f80000800003fff
    ],
          freelyPackedNat%[
              0x8000030180080000f802000200887ffc0600201ff,
              0xf8003800000000443ff000000817f80200000401ffc040021f00400000803fff
            ],
          freelyPackedNat%[
              0x8000030180080008f802001200807ffc0600081ff,
              0xf8003800001000043ff000000117f80200000081ffc040001f00400000103fff
            ],
          freelyPackedNat%[
              0x8000030180080100f802000200807ffc0600001ff,
              0xf8003801000002043ff000200017f80200800001ffc040401f00401000003fff
            ],
          freelyPackedNat%[
              0x8000030180081000f802000220807ffc0600401ff,
              0xf8003800008000043ff000001017f80200002001ffc040001f00400004003fff
            ],
          freelyPackedNat%[
              0x8000130180080400f802000200807ffc0600011ff,
              0xf8003800080000043ff000020017f80200080001ffc040001f00400100003fff
            ],
          freelyPackedNat%[
              0x4008040000000006000f80c00020108bffc3800240ff,
              0xf800c000000020403ff010000807f80400000401ffc080021f00800000803fff
            ],
          freelyPackedNat%[
              0x4008040000000006008f80c00120100bffc38000c0ff,
              0xf800c000001020003ff010000107f80400000081ffc080001f00800000103fff
            ],
          freelyPackedNat%[
              0x4008040000000006100f80c00020100bffc3800040ff,
              0xf800c001000022003ff010200007f80400800001ffc080401f00801000003fff
            ],
          freelyPackedNat%[
              0x4008040000000007000f80c00022100bffc3800440ff,
              0xf800c000008020003ff010001007f80400002001ffc080001f00800004003fff
            ],
          freelyPackedNat%[
              0x4008040100000006400f80c00020100bffc3800050ff,
              0xf800c000080020003ff010020007f80400080001ffc080001f00800100003fff
            ],
          freelyPackedNat%[
              0x201028038208000010000f801800200003ffc0100020ff,
              0xf8000600300010003ff00c040007f80100100001ffc020001f00200200003fff
            ],
          freelyPackedNat%[
              0x20102803e008000000000f801900200003ffc0140000ff,
              0xf8000680000010003ff00d000007f80120000001ffc020001f00240000003fff
            ],
          freelyPackedNat%[
              0x201028438008000000000f881800204003ffc0100000ff,
              0xf8200600000810003ff00c000007f88100000001ffc420001f10200000003fff
            ],
          freelyPackedNat%[
              0x221028038008000000800f821800200003ffc8100000ff,
              0xf8080600000010003ff08c000007f82100000001ffc020001f04200000003fff
            ],
          freelyPackedNat%[
              0x400408801003000048040f8000c0208003ffc0020000ff,
              0xf8400060000084003ff200800007f90010000001ffc804001f20020000003fff
            ]] :
        Array (ℕ)).getD
    i.val 0

/-- The basis or coefficient data for candidate 27 grouped 20254 genus 1 column basis 1 w 752 code
in the genus calculation.
-/
def candidate27Grouped20254Genus1ColumnBasis1W752Code (i : Fin 16) : ℕ :=
  (#[923, 410, 284, 956, 536, 788, 411, 285, 957, 537, 789, 829, 1207, 1340, 1338, 1173] :
        Array (ℕ)).getD
    i.val 0

private def candidate27Grouped20254Genus1ColumnBasis1W752L (i : Fin 16) : Fin 42 :=
  ⟨(candidate27Grouped20254Genus1ColumnBasis1W752Code i / 42) % 42,
    Nat.mod_lt _ (by decide)⟩
private def candidate27Grouped20254Genus1ColumnBasis1W752R (i : Fin 16) : Fin 42 :=
  ⟨candidate27Grouped20254Genus1ColumnBasis1W752Code i % 42, Nat.mod_lt _ (by decide)⟩
theorem candidate27Grouped20254Genus1ColumnBasis1W752Common :
    candidate27Grouped20254Genus1ColumnBasis1W752.all
        (fun c ↦
          (candidate27Grouped20254Genus1ColumnBasis1Base &&& c) ==
            candidate27Grouped20254Genus1ColumnBasis1Base) =
      true :=
  by decide +kernel
theorem candidate27Grouped20254Genus1ColumnBasis1W752Enough :
    candidate27Grouped20254Genus1ColumnBasis1W752.all
        (fun c ↦
          decide
            (2 ≤
              groupedContainedColumns candidate27Grouped20254Genus1ColumnBasis1Cols c)) =
      true :=
  groupedColumnCount_of_witnesses (by decide)
    candidate27Grouped20254Genus1ColumnBasis1W752
    candidate27Grouped20254Genus1ColumnBasis1Cols
    candidate27Grouped20254Genus1ColumnBasis1W752C
    candidate27Grouped20254Genus1ColumnBasis1V (by decide +kernel)
    candidate27Grouped20254Genus1ColumnBasis1Coords
    candidate27Grouped20254Genus1ColumnBasis1W752L
    candidate27Grouped20254Genus1ColumnBasis1W752R (by decide +kernel)

end Freely290
